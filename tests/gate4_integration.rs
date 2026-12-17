use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use zet::budget::BudgetMask;
use zet::cache::sha256_file;
use zet::oracle::run_dual_oracles;
use zet::{verify_file, ZetToolchain};

static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!("zet_g4_{}_{}_{}", tag, std::process::id(), id));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).expect("create temp dir");
        TempDir(p)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

#[test]
fn stdset_full_dual_oracle_footprints_and_nine_tier_ladder() {
    let tmp = TempDir::new("stdset");
    let tc = ZetToolchain::discover(Some(&repo_root())).unwrap();
    let entry = repo_root().join("stdlib").join("stdset.zet");
    let out_dir = tmp.path().join("out");

    let (env, arts, _) = verify_file(&entry, Some(&out_dir), &tc).expect("stdset Dual-Oracle PASS");
    let arts = arts.unwrap();

    let def_cnt = env.terms.iter().filter(|t| !t.is_base).count();
    let thm_cnt = env.thms.iter().filter(|t| !t.is_base).count();
    assert_eq!(def_cnt, 183, "expected 183 conservative defs in StdSet");
    assert_eq!(thm_cnt, 405, "expected 405 theorems in StdSet");

    // Verify Gate 4 artifact SHA-256 determinism anchor
    assert_eq!(
        sha256_file(&arts.manifest_path).unwrap(),
        "cd88ee20fa9d7fc097ee57b426448be1378fbbb1c1d692eddedd293eb3bbeaca"
    );
    assert_eq!(
        sha256_file(&arts.mm0_path).unwrap(),
        "c54a69b183c572e728f1aa279beff2a2e516dcdadc26cb5de3fe84ee784f7925"
    );
    assert_eq!(
        sha256_file(&arts.mmb_path).unwrap(),
        "2ffab46022d131d59aab79b3c148c3792317f08eb0e658466f892ecf7f440423"
    );

    // Measure standalone Dual-Oracle (mm0-c + audit_mmb_axioms.py) strictly < 2.0s
    let t0 = Instant::now();
    run_dual_oracles(
        &tc.mm0_c,
        &tc.auditor,
        &tc.spec_mm0,
        &tc.spec_sha256,
        &arts.mm0_path,
        &arts.mmb_path,
        &arts.manifest_path,
    )
    .expect("standalone Dual-Oracle PASS");
    let oracle_secs = t0.elapsed().as_secs_f64();
    assert!(oracle_secs < 2.0, "Dual-Oracle exceeded 2.0s budget: {:.3}s", oracle_secs);

    // Check exact minimal-tier footprints across all 9 tiers
    let z_mask = BudgetMask::from_profile("Z").unwrap();
    let z_no_pow = z_mask.diff(BudgetMask::from_axiom_name("ax_pow").unwrap());
    let fol = BudgetMask::FOL;

    let actual = |name: &str| env.thms[env.thm_by_name[name] as usize].actual_axioms;
    let set_axs = |name: &str| actual(name).set_axiom_names();

    for nm in ["opair_snd_eq", "peano_zero_not_succ", "rat_neg_invol", "auto_arith_fol_no_bloat"] {
        assert!(actual(nm).is_subset_of(fol), "{} should be FOL, got {:?}", nm, set_axs(nm));
    }
    assert_eq!(set_axs("russell_no_universal_set"), vec!["ax_sep"]);
    assert_eq!(set_axs("bin_union_comm"), vec!["ax_ext"]);
    assert_eq!(set_axs("bin_union_mk"), vec!["ax_pair", "ax_un"]);
    assert!(actual("peano_succ_inj").is_subset_of(z_no_pow), "peano_succ_inj={:?}", set_axs("peano_succ_inj"));
    assert!(actual("nat_add_total").is_subset_of(z_no_pow), "nat_add_total={:?}", set_axs("nat_add_total"));
    assert!(actual("nat_zero_mul").is_subset_of(z_no_pow), "nat_zero_mul={:?}", set_axs("nat_zero_mul"));

    for nm in [
        "nat_add_succ_l",
        "nat_add_comm",
        "nat_add_zero_inv",
        "nat_add_succ_inv",
        "nat_add_unique",
        "nat_add_assoc",
        "nat_mul_one_r",
        "nat_mul_succ_l",
        "nat_mul_comm",
        "int_add_comm",
        "int_add_zero_r",
        "int_add_zero_l",
        "int_add_neg_r",
        "int_add_neg_l",
        "int_neg_unique",
        "int_mul_comm",
        "rat_neg_total",
        "rat_add_comm",
        "int_add_zero_in_rat",
        "int_add_neg_in_rat",
    ] {
        assert!(actual(nm).is_subset_of(z_mask), "{} exceeded Z: {:?}", nm, set_axs(nm));
    }

    assert_eq!(set_axs("set_no_self_mem"), vec!["ax_pair", "ax_reg"]);
    assert_eq!(set_axs("set_no_two_cycle"), vec!["ax_pair", "ax_reg"]);
    assert_eq!(set_axs("rep_image_exists"), vec!["ax_rep"]);
    assert_eq!(set_axs("zfc_choice_fn_exists"), vec!["ax_ac"]);
    assert_eq!(set_axs("inacc1_universe_exists"), vec!["ax_inacc1"]);
    assert_eq!(set_axs("inacc2_nested_universes_exist"), vec!["ax_inacc2"]);
    assert_eq!(set_axs("tg_universe_above_exists"), vec!["ax_tg"]);
}

#[test]
fn gate1_gate2_gate3_zero_byte_drift_anchors() {
    let tmp = TempDir::new("drift");
    let tc = ZetToolchain::discover(Some(&repo_root())).unwrap();
    let anchors = [
        (
            "02_cantor",
            "stdlib/02_cantor.zet",
            "66a4ea4b9aeaeaf6e33bb55d14ffc06efc78b09adde6c13d2dfa847b9eec1de4",
            "e6f60345ff7992031b5ee2af2be9557f39810ebc0473ac717694ba506c798159",
            "ace7dd5c35efeb23bfb1506c2108a8acae1c2f1dd70330e2ca7a4ce0398b01c0",
        ),
        (
            "05_tagged_structures_and_budget_demo",
            "stdlib/05_tagged_structures_and_budget_demo.zet",
            "afcace3c94b1e35d0dd2a9d6e3f10253a67b00a49b164113b05de4a840895211",
            "b8775d35db0273624788ab64d9a2df68dfdb2bf8579831e0f1df349b991572a5",
            "749cf0ab35acb5744231001e11dfd6e861b1c58a263ef419fd5a4a3d90abbe16",
        ),
        (
            "06_auto_demo",
            "stdlib/06_auto_demo.zet",
            "7ef4ed4fe0dfba7ca1bb9fdf6fe4bd22909159241a5834621d2e9b9aeeb53963",
            "0326d7217752b9914af8170a90192c62ce6c78c8e8211563c4d6f18c05558c1a",
            "cc27a4d3b3a0c6be6951402c3a1e1e3013f6b5783329951e96afb841e323a8e6",
        ),
    ];
    for (stem, rel, eb, em0, emb) in anchors {
        let out = tmp.path().join(stem);
        let (_, arts, _) = verify_file(&repo_root().join(rel), Some(&out), &tc).unwrap();
        let arts = arts.unwrap();
        assert_eq!(sha256_file(&arts.manifest_path).unwrap(), eb, "{} .budget.json drift", stem);
        assert_eq!(sha256_file(&arts.mm0_path).unwrap(), em0, "{} .mm0 drift", stem);
        assert_eq!(sha256_file(&arts.mmb_path).unwrap(), emb, "{} .mmb drift", stem);
    }
}

#[test]
fn release_hygiene_vsix_and_benchmark_artifacts() {
    let root = repo_root();
    for rel in [
        "LICENSE",
        ".gitignore",
        "CHANGELOG.md",
        "README.md",
        "docs/WHITEPAPER.md",
        ".github/workflows/ci.yml",
        "benchmarks/run_benchmarks.py",
        "benchmarks/results.json",
        "benchmarks/BENCHMARK_REPORT.md",
        "tools/check_vsix_package.py",
    ] {
        assert!(root.join(rel).is_file(), "missing required release file: {}", rel);
    }

    let tmp = TempDir::new("vsix");
    let vsix = tmp.path().join("zet-lang.vsix");
    let out = Command::new("python3")
        .arg(root.join("tools").join("check_vsix_package.py"))
        .arg("--out")
        .arg(&vsix)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "check_vsix_package.py failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(vsix.is_file() && vsix.metadata().unwrap().len() > 1000);

    // If release binary exists, verify full cold `zet verify stdlib/stdset.zet` is < 2.0s
    let rel_bin = root.join("target").join("release").join("zet");
    if rel_bin.is_file() {
        let t0 = Instant::now();
        let r = Command::new(&rel_bin)
            .args(["verify"])
            .arg(root.join("stdlib").join("stdset.zet"))
            .output()
            .unwrap();
        let dt = t0.elapsed().as_secs_f64();
        assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
        assert!(dt < 2.0, "release cold verify stdset exceeded 2.0s: {:.3}s", dt);
    }
}
