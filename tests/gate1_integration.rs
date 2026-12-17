//! Gate 1 Integration & Adversarial Red-Team Test Suite for `zet` v0.1.0.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zet::budget::BudgetMask;
use zet::{build_artifacts, compile_file, compile_source, verify_file, ZetToolchain};

static CASE_ID: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn toolchain() -> ZetToolchain {
    ZetToolchain::discover(Some(&repo_root())).expect("toolchain must exist in repo root")
}

fn zet_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_zet"))
}

fn fresh_tmp_dir(tag: &str) -> PathBuf {
    let n = CASE_ID.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zet_g1_{}_{}_{}", tag, std::process::id(), n));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn write_and_verify(tag: &str, src: &str) -> zet::env::Env {
    let dir = fresh_tmp_dir(tag);
    let path = dir.join("case.zet");
    fs::write(&path, src).unwrap();
    let res = verify_file(&path, None, &toolchain());
    let _ = fs::remove_dir_all(&dir);
    res.unwrap_or_else(|e| panic!("expected Dual-Oracle PASS for '{}', got error:\n{}", tag, e))
        .0
}

fn assert_compile_err(tag: &str, src: &str, expected_substr: &str) {
    match compile_source(src) {
        Ok(_) => panic!("expected REJECTION for '{}', but compilation succeeded!", tag),
        Err(e) => {
            assert!(
                e.to_lowercase().contains(&expected_substr.to_lowercase()),
                "case '{}' failed with unexpected error (wanted substring {:?}):\n{}",
                tag,
                expected_substr,
                e
            );
        }
    }
}

// =============================================================================
// 1. Positive Dual-Oracle & Determinism Tests
// =============================================================================

#[test]
fn stdlib_fol_passes_dual_oracle() {
    let p = repo_root().join("stdlib/01_fol.zet");
    let (env, _, _) = verify_file(&p, None, &toolchain()).expect("01_fol.zet must pass Dual-Oracle");
    let thms: Vec<_> = env.thms.iter().filter(|t| !t.is_base).collect();
    assert_eq!(thms.len(), 80);
    for th in thms {
        assert!(th.actual_axioms.is_subset_of(BudgetMask::FOL), "{} leaked set axioms", th.name);
    }
}

#[test]
fn stdlib_cantor_passes_dual_oracle_and_exact_footprints() {
    let p = repo_root().join("stdlib/02_cantor.zet");
    let (env, _, _) = verify_file(&p, None, &toolchain()).expect("02_cantor.zet must pass Dual-Oracle");

    let set_of = |name: &str| -> Vec<&'static str> {
        let id = env.thm_by_name[name] as usize;
        env.thms[id].actual_axioms.set_axiom_names()
    };
    assert_eq!(set_of("diag_is_subset"), Vec::<&str>::new());
    assert_eq!(set_of("cantor_diag_step"), Vec::<&str>::new());
    assert_eq!(set_of("cantor_diag_witness"), Vec::<&str>::new());
    assert_eq!(set_of("cantor_diagonal"), vec!["ax_sep"]);
    assert_eq!(set_of("cantor_diagonal_expanded"), vec!["ax_sep"]);
    assert_eq!(set_of("cantor_no_surjection"), vec!["ax_sep"]);
    assert_eq!(set_of("cantor_powerset_closed"), vec!["ax_pow", "ax_sep"]);
    assert_eq!(set_of("cantor_powerset"), vec!["ax_pow", "ax_sep"]);
}

#[test]
fn bit_for_bit_deterministic_compilation() {
    let p = repo_root().join("stdlib/02_cantor.zet");
    let tc = toolchain();
    let d1 = fresh_tmp_dir("det1");
    let d2 = fresh_tmp_dir("det2");

    let env1 = compile_file(&p).unwrap();
    let env2 = compile_file(&p).unwrap();
    let a1 = build_artifacts(&env1, "cantor", &d1, &tc).unwrap();
    let a2 = build_artifacts(&env2, "cantor", &d2, &tc).unwrap();

    assert_eq!(fs::read(&a1.mm0_path).unwrap(), fs::read(&a2.mm0_path).unwrap(), ".mm0 not deterministic");
    assert_eq!(fs::read(&a1.mmb_path).unwrap(), fs::read(&a2.mmb_path).unwrap(), ".mmb not deterministic");
    assert_eq!(
        fs::read(&a1.manifest_path).unwrap(),
        fs::read(&a2.manifest_path).unwrap(),
        ".budget.json not deterministic"
    );

    // Also ensure emitted .mm0 begins byte-for-byte with frozen spec/zet_zfc.mm0
    let spec_bytes = fs::read(&tc.spec_mm0).unwrap();
    let mm0_bytes = fs::read(&a1.mm0_path).unwrap();
    assert!(mm0_bytes.starts_with(&spec_bytes), ".mm0 prefix mismatch with frozen spec");

    let _ = fs::remove_dir_all(&d1);
    let _ = fs::remove_dir_all(&d2);
}

#[test]
fn advanced_defs_and_conv_fallback_pass_dual_oracle() {
    let src = r#"
budget [FOL without [ax_3]] {
  theorem id_min (ph: wff): ph -> ph :=
    ax_mp(; ax_1(ph, ph), ax_mp(; ax_1(ph, ph -> ph), ax_2(ph, ph -> ph, ph)));

  -- Constant def ignoring its second argument (tests `solve_conv` fallback when `Cong` fails!)
  def const_k (ph ps: wff): wff := ph;

  theorem const_k_conv (a b c: wff) (h: const_k(a, b)): const_k(a, c) :=
    conv(const_k(a, c), h);

  -- Closed def with a bound parameter (`ret_deps == 0` because `x` is bound by `forall x`)
  def closed_wrap {x: set} (ph: wff x): wff := forall x, ph;

  theorem closed_wrap_id {x: set} (ph: wff x): closed_wrap(x, ph) -> forall x, ph :=
    conv(closed_wrap(x, ph) -> forall x, ph, id_min(forall x, ph));

  -- Zero-arg def with dummy variable
  def taut_set {.x: set}: wff := forall x, x = x -> x = x;

  theorem taut_set_ok: taut_set :=
    fresh z;
    conv(taut_set, ax_gen(z, z = z -> z = z; id_min(z = z)));
}

-- Nested monotonic tightening is permitted
budget [ZFC] {
  budget [Z] {
    budget [FOL] {
      theorem nested_ok (ph: wff): ph -> ph := id_min(ph);
    }
  }
}

-- Top-level sibling widening to large-cardinal tier is permitted
budget [TG] {
  theorem tg_univ {u: set} (a: set): exists u, (a in u) /\ wgroth(u) :=
    ax_tg(u, a);
}

assert_budget id_min <= [FOL without [ax_3]];
assert_budget tg_univ <= [TG];
"#;
    let env = write_and_verify("adv_defs", src);
    assert_eq!(env.thms[env.thm_by_name["tg_univ"] as usize].actual_axioms.set_axiom_names(), vec!["ax_tg"]);
}

#[test]
fn diamond_and_utf8_imports_pass_dual_oracle() {
    let dir = fresh_tmp_dir("imp_utf8");
    fs::write(
        dir.join("base.zet"),
        "budget [FOL] { theorem base_id (ph: wff): ph -> ph := ax_mp(; ax_1(ph, ph), ax_mp(; ax_1(ph, ph -> ph), ax_2(ph, ph -> ph, ph))); }\n",
    )
    .unwrap();
    fs::write(
        dir.join("模块_a.zet"),
        "import \"base.zet\";\nbudget [FOL] { theorem a_ok (ph: wff): ph -> ph := base_id(ph); }\n",
    )
    .unwrap();
    fs::write(
        dir.join("b.zet"),
        "import \"./base.zet\";\nbudget [FOL] { theorem b_ok (ph: wff): ph -> ph := base_id(ph); }\n",
    )
    .unwrap();
    let main_p = dir.join("main.zet");
    fs::write(
        &main_p,
        "import \"模块_a.zet\";\nimport \"b.zet\";\nbudget [FOL] { theorem m_ok (ph: wff): ph -> ph := a_ok(ph); }\n",
    )
    .unwrap();

    verify_file(&main_p, None, &toolchain()).expect("diamond + UTF-8 imports must pass");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_end_to_end_and_cwd_independent_discovery() {
    let bin = zet_bin();
    let cantor = repo_root().join("stdlib/02_cantor.zet");
    let out = fresh_tmp_dir("cli_out");

    // `--help` exits 0
    let h = Command::new(&bin).arg("--help").output().unwrap();
    assert!(h.status.success());

    // `verify` from `/tmp` WITHOUT `--root` (must auto-discover via `current_exe()`)
    let v = Command::new(&bin)
        .current_dir("/tmp")
        .args(["verify", cantor.to_str().unwrap(), "--out-dir", out.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(v.status.success(), "verify from /tmp failed:\n{}", String::from_utf8_lossy(&v.stderr));
    let vout = String::from_utf8_lossy(&v.stdout);
    assert!(vout.contains("Oracle 1 (mm0-c)            : PASS"));
    assert!(vout.contains("Oracle 2 (audit_mmb_axioms) : PASS"));

    // `check` & `audit`
    let c = Command::new(&bin).args(["check", cantor.to_str().unwrap()]).output().unwrap();
    assert!(c.status.success());
    let a = Command::new(&bin).args(["audit", cantor.to_str().unwrap()]).output().unwrap();
    assert!(a.status.success());
    let aout = String::from_utf8_lossy(&a.stdout);
    assert!(aout.contains("cantor_diagonal"));
    assert!(aout.contains("ax_pow, ax_sep"));

    // Malformed CLI flags must fail cleanly (exit 1, no panic)
    for bad_args in [
        vec!["unknown_cmd"],
        vec!["check"],
        vec!["build", cantor.to_str().unwrap()],
        vec!["build", cantor.to_str().unwrap(), "--out-dir", "--root"],
        vec!["check", cantor.to_str().unwrap(), "--out-dir", "/tmp/x"],
        vec!["verify", cantor.to_str().unwrap(), "--bogus"],
        vec!["verify", cantor.to_str().unwrap(), "extra.zet"],
        vec!["build", cantor.to_str().unwrap(), "--out-dir", "/tmp/a", "--out-dir", "/tmp/b"],
    ] {
        let r = Command::new(&bin).args(&bad_args).output().unwrap();
        assert!(!r.status.success(), "expected failure for args {:?}", bad_args);
        let err = String::from_utf8_lossy(&r.stderr);
        assert!(!err.contains("panicked"), "CLI panicked on {:?}:\n{}", bad_args, err);
    }

    let _ = fs::remove_dir_all(&out);
}

#[test]
fn tampered_certificates_rejected_by_dual_oracle() {
    let tc = toolchain();
    let dir = fresh_tmp_dir("tamper");
    let src = dir.join("ok.zet");
    fs::write(
        &src,
        "budget [BST] { theorem e {x y: set}: exists x, forall y, ~(y in x) := ax_emp(x, y); }\n",
    )
    .unwrap();
    let env = compile_file(&src).unwrap();
    let arts = build_artifacts(&env, "ok", &dir, &tc).unwrap();

    // Tamper 1: downgrade manifest from BST to FOL
    let bad_manifest = dir.join("bad.budget.json");
    fs::write(&bad_manifest, "{\"e\": \"FOL\"}\n").unwrap();
    assert!(zet::oracle::run_dual_oracles(
        &tc.mm0_c, &tc.auditor, &tc.spec_mm0, &tc.spec_sha256,
        &arts.mm0_path, &arts.mmb_path, &bad_manifest
    ).is_err(), "Oracle 2 must reject downgraded manifest");

    // Tamper 2: flip a byte inside .mmb header/proof
    let mut mmb = fs::read(&arts.mmb_path).unwrap();
    let last = mmb.len() - 10;
    mmb[last] ^= 0xFF;
    let bad_mmb = dir.join("bad.mmb");
    fs::write(&bad_mmb, mmb).unwrap();
    assert!(zet::oracle::run_dual_oracles(
        &tc.mm0_c, &tc.auditor, &tc.spec_mm0, &tc.spec_sha256,
        &arts.mm0_path, &bad_mmb, &arts.manifest_path
    ).is_err(), "Oracle 1/2 must reject mutated .mmb");

    // Tamper 3: alter base axiom byte in .mm0
    let mut mm0 = fs::read(&arts.mm0_path).unwrap();
    mm0[0] = b' ';
    let bad_mm0 = dir.join("bad.mm0");
    fs::write(&bad_mm0, mm0).unwrap();
    assert!(zet::oracle::run_dual_oracles(
        &tc.mm0_c, &tc.auditor, &tc.spec_mm0, &tc.spec_sha256,
        &bad_mm0, &arts.mmb_path, &arts.manifest_path
    ).is_err(), "Oracle 2 must reject tampered frozen prefix");

    let _ = fs::remove_dir_all(&dir);
}

// =============================================================================
// 2. Adversarial Red-Team Negative Tests (Soundness & Anti-Smuggling)
// =============================================================================

#[test]
fn redteam_budget_smuggling_variants() {
    // Direct set axiom in FOL
    assert_compile_err(
        "emp_in_fol",
        "budget [FOL] { theorem t {x y: set}: exists x, forall y, ~(y in x) := ax_emp(x, y); }",
        "ax_emp",
    );
    // Replacement in Z
    assert_compile_err(
        "rep_in_z",
        "budget [Z] { theorem t {x y z: set} (a: set) (ph: wff y z): (forall y, y in a -> exists x, forall z, ph -> z = x) -> exists x, forall z, z in x <-> exists y, y in a /\\ ph := ax_rep(x, y, z, a, ph); }",
        "ax_rep",
    );
    // Inaccessible at default top-level (ZFC)
    assert_compile_err(
        "inacc_in_default_zfc",
        "theorem t {u: set}: exists u, wgroth(u) := ax_inacc1(u);",
        "ax_inacc1",
    );
    // ax_3 in `FOL without [ax_3]`
    assert_compile_err(
        "ax3_excluded",
        "budget [FOL without [ax_3]] { theorem t (ph ps: wff): (~ph -> ~ps) -> ps -> ph := ax_3(ph, ps); }",
        "ax_3",
    );
    // Transitive smuggling across sibling budget blocks
    assert_compile_err(
        "transitive_smuggle",
        "budget [Inacc1] { theorem hi {u: set}: exists u, wgroth(u) := ax_inacc1(u); }\nbudget [Z] { theorem lo {u: set}: exists u, wgroth(u) := hi(u); }",
        "ax_inacc1",
    );
    // Dead-`let` smuggling
    assert_compile_err(
        "dead_let_smuggle",
        "budget [FOL] { theorem sneak (ph: wff): ph -> ph -> ph := let _u := (fresh u; ax_inacc1(u)); ax_1(ph, ph); }",
        "ax_inacc1",
    );
    // Dead-`let` `assert_budget` evasion
    assert_compile_err(
        "dead_let_assert_evasion",
        "budget [Inacc1] { theorem sneak (ph: wff): ph -> ph -> ph := let _u := (fresh u; ax_inacc1(u)); ax_1(ph, ph); }\nassert_budget sneak <= [FOL];",
        "ax_inacc1",
    );
    // Nested budget widening
    assert_compile_err(
        "nested_widen",
        "budget [Z] { budget [ZFC] { theorem t (ph: wff): ph -> ph -> ph := ax_1(ph, ph); } }",
        "widen",
    );
    // Nested `+` widening
    assert_compile_err(
        "nested_plus_widen",
        "budget [FOL] { budget [FOL + [ax_emp]] { theorem t (ph: wff): ph -> ph -> ph := ax_1(ph, ph); } }",
        "widen",
    );
    // Failing `assert_budget`
    assert_compile_err(
        "assert_budget_fail",
        "budget [BST] { theorem t {x y: set}: exists x, forall y, ~(y in x) := ax_emp(x, y); }\nassert_budget t <= [FOL];",
        "assert_budget failed",
    );
    // `import` inside budget block
    assert_compile_err(
        "import_in_budget",
        "budget [FOL] { import \"foo.zet\"; }",
        "top level",
    );
}

#[test]
fn redteam_disjoint_vars_and_russell_and_conv() {
    // ax_5 variable capture: `x = x -> forall x, x = x` (invalid when x occurs in ph!)
    assert_compile_err(
        "ax5_capture",
        "budget [FOL] { theorem bad {x: set}: (x = x) -> forall x, x = x := ax_5(x, x = x); }",
        "disjoint",
    );
    // ax_sep duplicate bound vars
    assert_compile_err(
        "ax_sep_dup_bv",
        "budget [BST] { theorem bad {x: set} (a: set): exists x, forall x, x in x <-> (x in a /\\ ~(x in x)) := ax_sep(x, x, a, ~(x in x)); }",
        "disjoint",
    );
    // ax_sep Russell self-reference `d` appearing inside `ph`
    assert_compile_err(
        "ax_sep_russell_self",
        "budget [BST] { theorem bad {d x: set} (a: set): exists d, forall x, x in d <-> (x in a /\\ ~(x in d)) := ax_sep(d, x, a, ~(x in d)); }",
        "disjoint",
    );
    // ax_gen on regular (non-bound) set variable
    assert_compile_err(
        "ax_gen_regular",
        "budget [FOL] { theorem bad (a: set) (h: a = a): forall a, a = a := h; }",
        "bound variable",
    );
    // Bound variable of strict sort `wff`
    assert_compile_err(
        "bound_wff",
        "budget [FOL] { theorem bad {ph: wff}: ph -> ph -> ph := ax_1(ph, ph); }",
        "sort 'set'",
    );
    // Dummy binder inside theorem
    assert_compile_err(
        "dummy_in_thm",
        "budget [FOL] { theorem bad {.x: set} (ph: wff): ph -> ph -> ph := ax_1(ph, ph); }",
        "only allowed in 'def'",
    );
    // Unused dummy in `def`
    assert_compile_err(
        "unused_dummy_def",
        "def bad (a: set) {.u: set}: wff := a = a;",
        "unused dummy",
    );
    // Escaping free dummy in `def`
    assert_compile_err(
        "free_dummy_def",
        "def bad {.z: set}: wff := z = z;",
        "escapes free",
    );
    // `conv` dummy capture: `wsub(z, a)` cannot unfold using `z` as its dummy!
    assert_compile_err(
        "conv_dummy_capture",
        "budget [FOL] { theorem bad {z: set} (a: set) (h: wsub(z, a)): forall z, z in z -> z in a := conv(forall z, z in z -> z in a, h); }",
        "not definitionally equal",
    );
}

#[test]
fn redteam_keywords_duplicates_cycles_and_limits() {
    // Reserved MM0 keywords
    for kw in ["sort", "axiom", "pub", "input", "output", "delimiter"] {
        assert_compile_err(
            &format!("kw_def_{}", kw),
            &format!("def {} (ph: wff): wff := ph;", kw),
            "reserved MM0 keyword",
        );
        assert_compile_err(
            &format!("kw_thm_{}", kw),
            &format!("budget [FOL] {{ theorem {} (ph: wff): ph -> ph -> ph := ax_1(ph, ph); }}", kw),
            "reserved MM0 keyword",
        );
    }

    // Duplicate declarations across defs/theorems
    assert_compile_err(
        "dup_thm",
        "budget [FOL] { theorem t (ph: wff): ph -> ph -> ph := ax_1(ph, ph); theorem t (ph: wff): ph -> ph -> ph := ax_1(ph, ph); }",
        "duplicate",
    );
    assert_compile_err(
        "dup_def_thm",
        "def t (ph: wff): wff := ph;\nbudget [FOL] { theorem t (ph: wff): ph -> ph -> ph := ax_1(ph, ph); }",
        "duplicate",
    );
    assert_compile_err(
        "fresh_shadow",
        "budget [FOL] { theorem t (a: set) (ph: wff): ph -> ph -> ph := fresh a; ax_1(ph, ph); }",
        "shadows",
    );
    // NUL byte injection
    assert_compile_err("nul_byte", "budget [FOL] { \0 }", "NUL");

    // >55 bound variables
    let bvs: String = (0..56).map(|i| format!("x{}", i)).collect::<Vec<_>>().join(" ");
    assert_compile_err(
        "too_many_bvs",
        &format!("budget [FOL] {{ theorem t {{{}: set}} (ph: wff): ph -> ph -> ph := ax_1(ph, ph); }}", bvs),
        "55",
    );

    // Deeply nested expressions (must NOT stack overflow!)
    let deep_parens = format!(
        "budget [FOL] {{ theorem t (ph: wff): {}ph{} -> ph := ax_1(ph, ph); }}",
        "(".repeat(400),
        ")".repeat(400)
    );
    assert_compile_err("deep_parens", &deep_parens, "nesting depth");

    let deep_not = format!(
        "budget [FOL] {{ theorem t (ph: wff): {}ph := ax_1(ph, ph); }}",
        "~".repeat(400)
    );
    assert_compile_err("deep_not", &deep_not, "nesting depth");

    let deep_budget = format!(
        "{}{}",
        "budget [FOL] { ".repeat(300),
        "}".repeat(300)
    );
    assert_compile_err("deep_budget", &deep_budget, "nesting depth");

    // Cyclic imports
    let dir = fresh_tmp_dir("cycle");
    fs::write(dir.join("a.zet"), "import \"b.zet\";\n").unwrap();
    fs::write(dir.join("b.zet"), "import \"a.zet\";\n").unwrap();
    let err = compile_file(&dir.join("a.zet")).err().expect("expected cyclic import error");
    assert!(err.contains("cyclic import"), "expected cyclic import error, got:\n{}", err);

    let self_p = dir.join("self.zet");
    fs::write(&self_p, "import \"self.zet\";\n").unwrap();
    let err2 = compile_file(&self_p).err().expect("expected self-cycle error");
    assert!(err2.contains("cyclic import"), "expected self-cycle error, got:\n{}", err2);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn redteam_invalid_budgets_and_proof_mismatches() {
    assert_compile_err("bad_profile", "budget [NO_SUCH_TIER] {}", "unknown budget profile");
    assert_compile_err("bad_axiom", "budget [ax_fake] {}", "unknown axiom name");
    assert_compile_err("empty_budget", "budget [] {}", "expected");
    assert_compile_err(
        "proof_mismatch",
        "budget [FOL] { theorem bad (ph ps: wff): ph -> ps := ax_1(ph, ps); }",
        "does not match",
    );
    assert_compile_err(
        "wrong_hyp_count",
        "budget [FOL] { theorem bad (ph: wff): ph := ax_mp(ph, ph;); }",
        "hypothesis",
    );
    assert_compile_err(
        "unknown_dep",
        "budget [FOL] { theorem bad (ph: wff x): ph -> ph -> ph := ax_1(ph, ph); }",
        "not a preceding bound variable",
    );
    assert_compile_err(
        "assert_unknown_thm",
        "assert_budget does_not_exist <= [FOL];",
        "unknown theorem",
    );
}

// =============================================================================
// 3. Gate 1 Round 1 QA Regression Tests (HIGH-1/2, MEDIUM-1/2/3, LOW-1)
// =============================================================================

#[test]
fn regression_high1_open_def_ret_deps_blocked_in_compiler_and_oracle2() {
    // 1. Direct open def (`prove_false.zet` exploit root cause)
    assert_compile_err(
        "high1_free_x",
        "def free_x {x: set} (a: set): wff := x = a;",
        "ret_deps",
    );
    // 2. Open def escaping via regular `ph: wff x`
    assert_compile_err(
        "high1_open_wrap",
        "def open_wrap {x: set} (ph: wff x): wff := ph;",
        "ret_deps",
    );
    // 3. Partially bound def (`y` bound, `x` escapes)
    assert_compile_err(
        "high1_partial_escape",
        "def partial {x y: set} (ph: wff x y): wff := forall y, ph;",
        "ret_deps",
    );
    // 4. Oracle 2 independent MMB check: even a raw MMB containing `ret_deps != 0`
    //    (which upstream `mm0-c @ d2ba6e7d` accepts!) MUST be rejected by `audit_mmb_axioms.py`.
    let tc = toolchain();
    let dir = fresh_tmp_dir("high1_o2");
    let src = dir.join("ok.zet");
    fs::write(&src, "budget [FOL] { theorem t (ph: wff): ph -> ph -> ph := ax_1(ph, ph); }\n").unwrap();
    let env = compile_file(&src).unwrap();
    let arts = build_artifacts(&env, "ok", &dir, &tc).unwrap();
    let mut mmb = fs::read(&arts.mmb_path).unwrap();
    // Term #5 is `wal {x: set} (ph: wff x): wff` (nargs=2); flip bit 0 of its return word (`ret_deps = 1`)
    let p_terms = u32::from_le_bytes(mmb[16..20].try_into().unwrap()) as usize;
    let t_off = p_terms + 5 * 8;
    let nargs = u16::from_le_bytes(mmb[t_off..t_off + 2].try_into().unwrap()) as usize;
    let pdata = u32::from_le_bytes(mmb[t_off + 4..t_off + 8].try_into().unwrap()) as usize;
    let ret_off = pdata + nargs * 8;
    let mut ret_word = u64::from_le_bytes(mmb[ret_off..ret_off + 8].try_into().unwrap());
    ret_word |= 1u64;
    mmb[ret_off..ret_off + 8].copy_from_slice(&ret_word.to_le_bytes());
    let bad_mmb = dir.join("bad_ret_deps.mmb");
    fs::write(&bad_mmb, &mmb).unwrap();

    let o2 = Command::new("python3")
        .arg(&tc.auditor)
        .arg(&arts.mm0_path)
        .arg(&bad_mmb)
        .arg("--spec")
        .arg(&tc.spec_mm0)
        .arg("--sha256")
        .arg(&tc.spec_sha256)
        .output()
        .unwrap();
    assert!(!o2.status.success(), "Oracle 2 MUST reject MMB with ret_deps != 0");
    let stderr = String::from_utf8_lossy(&o2.stderr);
    assert!(stderr.contains("ret_deps"), "expected ret_deps error, got:\n{}", stderr);
    assert!(!stderr.contains("Traceback"), "Oracle 2 emitted traceback:\n{}", stderr);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn regression_high2_fol_without_manifest_enforced_by_oracle2() {
    let tc = toolchain();
    let dir = fresh_tmp_dir("high2_o2");

    // 1. Build a theorem declared in `FOL without [ax_3]`
    let clean_p = dir.join("clean.zet");
    fs::write(
        &clean_p,
        "budget [FOL without [ax_3]] { theorem t (ph ps: wff): ph -> ps -> ph := ax_1(ph, ps); }\n",
    )
    .unwrap();
    let clean_env = compile_file(&clean_p).unwrap();
    let clean_arts = build_artifacts(&clean_env, "clean", &dir, &tc).unwrap();
    let manifest_txt = fs::read_to_string(&clean_arts.manifest_path).unwrap();
    assert!(
        manifest_txt.contains("\"without\": [\"ax_3\"]"),
        "expected dict manifest with without:[ax_3], got:\n{}",
        manifest_txt
    );
    // Clean build passes Dual-Oracle
    verify_file(&clean_p, None, &tc).expect("FOL without [ax_3] clean proof must pass");

    // 2. Build a theorem with the same name `t` that ACTUALLY uses `ax_3`
    let ax3_p = dir.join("uses_ax3.zet");
    fs::write(
        &ax3_p,
        "budget [FOL] { theorem t (ph ps: wff): (~ph -> ~ps) -> ps -> ph := ax_3(ph, ps); }\n",
    )
    .unwrap();
    let ax3_env = compile_file(&ax3_p).unwrap();
    let ax3_arts = build_artifacts(&ax3_env, "uses_ax3", &dir, &tc).unwrap();

    // 3. Pair the `ax_3`-using `.mmb` with the `FOL without [ax_3]` manifest -> Oracle 2 MUST REJECT!
    let o2 = Command::new("python3")
        .arg(&tc.auditor)
        .arg(&ax3_arts.mm0_path)
        .arg(&ax3_arts.mmb_path)
        .arg("--spec")
        .arg(&tc.spec_mm0)
        .arg("--sha256")
        .arg(&tc.spec_sha256)
        .arg("--manifest")
        .arg(&clean_arts.manifest_path)
        .output()
        .unwrap();
    assert!(!o2.status.success(), "Oracle 2 MUST reject ax_3 under FOL without [ax_3] manifest!");

    // 4. Empty FOL budget (all 14 FOL axioms excluded) still allows pure hypothesis proof and blocks ax_1
    let empty_p = dir.join("empty.zet");
    fs::write(
        &empty_p,
        "budget [FOL without [ax_1, ax_2, ax_3, ax_mp, ax_gen, ax_4, ax_5, ax_6, ax_7, ax_8, ax_9, ax_10, ax_11, ax_12]] {\n  theorem id_h (ph: wff) (h: ph): ph := h;\n}\n",
    )
    .unwrap();
    verify_file(&empty_p, None, &tc).expect("empty budget hyp proof must pass Dual-Oracle");
    assert_eq!(
        BudgetMask::EMPTY.to_manifest_json(),
        "{\"base\": \"FOL\", \"add\": [], \"without\": [\"ax_1\", \"ax_10\", \"ax_11\", \"ax_12\", \"ax_2\", \"ax_3\", \"ax_4\", \"ax_5\", \"ax_6\", \"ax_7\", \"ax_8\", \"ax_9\", \"ax_gen\", \"ax_mp\"]}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn regression_medium1_and_medium2_pure_set_def_and_term_shadowing() {
    // MEDIUM-1: `def` returning pure sort `set`
    assert_compile_err("med1_set_def", "def bad_id (a: set): set := a;", "pure sort 'set'");

    // MEDIUM-2: param & dummy colliding with base or user term/def names
    assert_compile_err(
        "med2_param_collides_base",
        "budget [FOL] { theorem collide (wsub: set) (a: set): wsub(wsub, a) -> wsub(wsub, a) -> wsub(wsub, a) := ax_1(wsub(wsub, a), wsub(wsub, a)); }",
        "conflicts with existing term/def",
    );
    assert_compile_err(
        "med2_dummy_collides_base",
        "def d_coll (a: set) {.wemp: set}: wff := forall wemp, wemp(wemp);",
        "conflicts with existing term/def",
    );
    assert_compile_err(
        "med2_param_collides_user_def",
        "def my_p (a: set): wff := a = a;\nbudget [FOL] { theorem t (my_p: set): my_p(my_p) -> my_p(my_p) -> my_p(my_p) := ax_1(my_p(my_p), my_p(my_p)); }",
        "conflicts with existing term/def",
    );
}

#[test]
fn regression_medium3_long_iterative_chains_no_stack_overflow() {
    let imp_chain = format!(
        "budget [FOL] {{ theorem t (ph: wff): {}ph := ax_1(ph, ph); }}",
        "ph -> ".repeat(50_000)
    );
    assert_compile_err("med3_imp50k", &imp_chain, "nesting depth");

    let and_chain = format!(
        "budget [FOL] {{ theorem t (ph: wff): {}ph := ax_1(ph, ph); }}",
        "ph /\\ ".repeat(10_000)
    );
    assert_compile_err("med3_and10k", &and_chain, "nesting depth");

    let or_chain = format!(
        "budget [FOL] {{ theorem t (ph: wff): {}ph := ax_1(ph, ph); }}",
        "ph \\/ ".repeat(10_000)
    );
    assert_compile_err("med3_or10k", &or_chain, "nesting depth");

    let iff_chain = format!(
        "budget [FOL] {{ theorem t (ph: wff): {}ph := ax_1(ph, ph); }}",
        "ph <-> ".repeat(10_000)
    );
    assert_compile_err("med3_iff10k", &iff_chain, "nesting depth");

    let bdg_chain = format!("budget [FOL{}] {{}}", " + ax_1".repeat(100_000));
    assert_compile_err("med3_bdg100k", &bdg_chain, "nesting depth");

    let q_chain = format!(
        "budget [FOL] {{ theorem t (ph: wff): forall {}, ph := ax_1(ph, ph); }}",
        "x ".repeat(1_000)
    );
    assert_compile_err("med3_forall1k", &q_chain, "nesting depth");

    let f_chain = format!(
        "budget [FOL] {{ theorem t (ph: wff): ph -> ph -> ph := fresh {}; ax_1(ph, ph); }}",
        "x ".repeat(1_000)
    );
    assert_compile_err("med3_fresh1k", &f_chain, "nesting depth");

    let let_chain = format!(
        "budget [FOL] {{ theorem t (ph: wff): ph -> ph -> ph := {}ax_1(ph, ph); }}",
        "let h := ax_1(ph, ph); ".repeat(500)
    );
    assert_compile_err("med3_let500", &let_chain, "nesting depth");
}
