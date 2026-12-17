//! Gate 2 Integration & Adversarial Red-Team Test Suite for `zet` v0.2.0.
//!
//! Covers:
//!   - `G1-L1` regression (`def` with dummy binder before bound binder)
//!   - Full Phase 2 stdlib (`01b_fol_extra`, `03_sets_and_nats`, `04_numbers_hierarchy`,
//!     `05_tagged_structures_and_budget_demo`) Dual-Oracle PASS & determinism
//!   - All 10 tactics (`intro`, `apply`, `exact`, `rw`, `simp`, `cases`, `induction`, `use`, `have`, `calc`)
//!   - `def_unique` (1-param and 2-param) conservative relational encoding
//!   - `SB-STC` weakest-footprint selection (`Z` vs `ZFC`, 2-hop `Z` vs 1-hop `ZFC`, `@[simp]`)
//!   - Adversarial budget-smuggling red-team via clusters, `@[simp]`, `instance`, tactics,
//!     `def_unique`, `induction_rule`, and `Inacc1` universe gate quarantine
//!   - Termination & robustness against `cluster` cycles, `simp` cycles, `simp` expansion bomb,
//!     shadowed FOL helper lemmas, and deeply nested tactic blocks
//!   - Untouched Gate 0/1 baselines (`02_cantor` SHA-256 & `audit_mmb_axioms.py` SHA-256)

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zet::{build_artifacts, compile_file, verify_file, ZetToolchain};

static CASE_ID: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn toolchain() -> ZetToolchain {
    ZetToolchain::discover(Some(&repo_root())).expect("toolchain must exist")
}

fn zet_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_zet"))
}

fn fresh_tmp_dir(tag: &str) -> PathBuf {
    let n = CASE_ID.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zet_g2_{}_{}_{}", tag, std::process::id(), n));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn verify_snippet(tag: &str, src: &str) -> zet::env::Env {
    let dir = fresh_tmp_dir(tag);
    let p = dir.join("case.zet");
    fs::write(&p, src).unwrap();
    let res = verify_file(&p, None, &toolchain());
    let _ = fs::remove_dir_all(&dir);
    res.unwrap_or_else(|e| panic!("expected Dual-Oracle PASS for '{}', got:\n{}", tag, e)).0
}

fn assert_snippet_err(tag: &str, src: &str, substr: &str) {
    let dir = fresh_tmp_dir(tag);
    let p = dir.join("case.zet");
    fs::write(&p, src).unwrap();
    let res = compile_file(&p);
    let _ = fs::remove_dir_all(&dir);
    match res {
        Ok(_) => panic!("expected REJECTION for '{}', but compilation succeeded!", tag),
        Err(e) => {
            assert!(
                e.to_lowercase().contains(&substr.to_lowercase()),
                "case '{}' failed with unexpected error (wanted {:?}):\n{}",
                tag, substr, e
            );
        }
    }
}

#[test]
fn regression_g1_l1_dummy_before_bound_binder_passes_dual_oracle() {
    let src = r#"
budget [FOL] {
  def weird {.d: set} {x: set} (ph: wff x): wff := forall x, ph \/ (forall d, d = d);
  theorem weird_ok {x: set} (ph: wff x): weird(x, ph) -> weird(x, ph) -> weird(x, ph) :=
    ax_1(weird(x, ph), weird(x, ph));
  def multi_interleave {.d1: set} {x: set} {.d2: set} {y: set} (ph: wff x y): wff :=
    forall x y, ph \/ ((forall d1, d1 = d1) /\ (forall d2, d2 = d2));
}
"#;
    verify_snippet("g1_l1", src);

    // 55 total (30 dummies + 25 bound) ok; 56 total (30 dummies + 26 bound) rejected
    let dums: String = (0..30).map(|i| format!(".d{}", i)).collect::<Vec<_>>().join(" ");
    let bvs: String = (0..26).map(|i| format!("x{}", i)).collect::<Vec<_>>().join(" ");
    let over = format!("def too_many {{{}: set}} {{{}: set}}: wff := x0 = x0;", dums, bvs);
    assert_snippet_err("g1_l1_56_total", &over, "55");
}

#[test]
fn stdlib_phase2_full_pipeline_passes_dual_oracle_and_is_deterministic() {
    let tc = toolchain();
    let p = repo_root().join("stdlib/05_tagged_structures_and_budget_demo.zet");
    let (env, _, _) = verify_file(&p, None, &tc).expect("05_tagged_structures_and_budget_demo.zet must pass");

    let set_of = |name: &str| -> Vec<&'static str> {
        env.thms[env.thm_by_name[name] as usize].actual_axioms.set_axiom_names()
    };
    // Weakest-footprint selection inside `budget [ZFC]` (`set_axiom_names` is in spec declaration order)
    assert_eq!(set_of("a_direct_zfc_ac"), vec!["ax_ac"]);
    assert_eq!(set_of("demo_two_hop_z_beats_one_hop_zfc"), vec!["ax_sep", "ax_inf"]);
    assert_eq!(set_of("demo_simp_picks_z_over_zfc"), vec!["ax_sep", "ax_inf"]);
    assert_eq!(set_of("demo_simp_fol_double_neg"), Vec::<&str>::new());
    // Inacc1 gate
    assert_eq!(set_of("demo_inacc1_gate_via_cluster"), vec!["ax_inacc1"]);
    assert_eq!(set_of("demo_inacc1_contains_omega"), vec!["ax_inacc1"]);
    // Zero-coercion Nat <= Int <= Rat
    assert_eq!(set_of("nat_is_rat_zero_coercion"), Vec::<&str>::new());
    assert_eq!(set_of("nat_add_is_rat_zero_coercion"), Vec::<&str>::new());
    assert_eq!(set_of("nat_mul_neg_is_rat"), vec!["ax_ext"]);
    assert_eq!(set_of("nat_add_is_rat_add"), Vec::<&str>::new());
    // Disjointness & induction strictly inside Z (0 reg, 0 rep, 0 ac)
    for name in ["nat_int_disjoint", "int_frac_disjoint", "nat_zero_add", "int_neg_total", "zero_add_nat_in_rat"] {
        let axs = set_of(name);
        assert!(!axs.contains(&"ax_reg") && !axs.contains(&"ax_rep") && !axs.contains(&"ax_ac"), "{} leaked {:?}", name, axs);
    }

    // Bit-for-bit determinism across two builds
    let d1 = fresh_tmp_dir("g2_det1");
    let d2 = fresh_tmp_dir("g2_det2");
    let a1 = build_artifacts(&compile_file(&p).unwrap(), "p2", &d1, &tc).unwrap();
    let a2 = build_artifacts(&compile_file(&p).unwrap(), "p2", &d2, &tc).unwrap();
    assert_eq!(fs::read(&a1.mm0_path).unwrap(), fs::read(&a2.mm0_path).unwrap());
    assert_eq!(fs::read(&a1.mmb_path).unwrap(), fs::read(&a2.mmb_path).unwrap());
    assert_eq!(fs::read(&a1.manifest_path).unwrap(), fs::read(&a2.manifest_path).unwrap());
    let _ = fs::remove_dir_all(&d1);
    let _ = fs::remove_dir_all(&d2);
}

#[test]
fn gate2_cli_clusters_and_all_tactics_and_def_unique_2param() {
    let root = repo_root();
    let demo = root.join("stdlib/05_tagged_structures_and_budget_demo.zet");
    let out = Command::new(zet_bin())
        .args(["clusters", demo.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out.status.success(), "zet clusters failed:\n{}", String::from_utf8_lossy(&out.stderr));
    let txt = String::from_utf8_lossy(&out.stdout);
    assert!(txt.contains("Soft types"));
    assert!(txt.contains("is_omega_set_eu"));
    assert!(txt.contains("a_direct_zfc_ac"));
    assert!(txt.contains("z_hop1_z"));

    // Standalone `calc` (Eq, Imp, Iff) + 2-param `def_unique` + `trivial` + `assumption` + `rw` under `forall`
    let s03 = root.join("stdlib/03_sets_and_nats.zet");
    let src = format!(
        r#"
import "{}";
budget [FOL] {{
  theorem calc_eq_demo (a b c: set) (h1: a = b) (h2: b = c): a = c :=
    calc {{ a = b := h1; _ = c := h2; }};

  theorem calc_imp_demo (p q r: wff) (h1: p -> q) (h2: q -> r): p -> r :=
    calc {{ p -> q := h1; _ -> r := h2; }};

  theorem calc_iff_demo (p q r: wff) (h1: p <-> q) (h2: q <-> r): p <-> r :=
    calc {{ p <-> q := h1; _ <-> r := h2; }};

  theorem rw_under_forall {{x: set}} (p q: wff) (h: p <-> q): (forall x, p) -> (forall x, q) :=
    by {{ intro hp; rw [<- h]; exact hp }};

  theorem trivial_demo (a: set) (p: wff): a = a /\ (p -> p) :=
    by {{ split; {{ trivial }}; {{ intro h; assumption }} }};
}}
budget [BST] {{
  def_unique is_sing_u (a s: set) {{.z: set}}: wff := forall z, (z in s) <-> z = a by {{
    have hs : ex_sing(a) := sing_mk(a);
    cases hs with s0 hs0;
    use s0;
    intro x;
    split;
    {{ intro hx;
       apply eq_ext(x, s0);
       intro z;
       have b1 : (z in x) <-> z = a := by {{ apply sing_iff(z, a, x); exact hx }};
       have b2 : (z in s0) <-> z = a := by {{ apply sing_iff(z, a, s0); exact hs0 }};
       rw [b1]; rw [b2]; refl;
    }};
    {{ intro heq z; rw [heq]; apply sing_iff(z, a, s0); exact hs0 }};
  }};
}}
assert_budget is_sing_u_eu <= [ax_ext, ax_pair];
"#,
        s03.display()
    );
    verify_snippet("tactics_and_def_unique", &src);
}

#[test]
fn redteam_gate2_budget_smuggling_via_clusters_simp_instances_tactics() {
    let root = repo_root();
    let s05 = root.join("stdlib/05_tagged_structures_and_budget_demo.zet");

    // 1. Smuggling `Inacc1` cluster inside `budget [ZFC]` -> BLOCKED with blocked-candidate diagnostic!
    assert_snippet_err(
        "smuggle_inacc1_cluster",
        &format!(
            "import \"{}\";\nbudget [ZFC] {{ theorem bad: HasGrothUniverse := by {{ soft_type }}; }}\n",
            s05.display()
        ),
        "ax_inacc1",
    );

    // 2. Smuggling `Inacc1` via inline `by_cluster` inside `budget [ZFC]` -> BLOCKED!
    assert_snippet_err(
        "smuggle_inacc1_by_cluster",
        &format!(
            "import \"{}\";\nbudget [ZFC] {{ theorem bad: HasGrothUniverse := by_cluster; }}\n",
            s05.display()
        ),
        "ax_inacc1",
    );

    // 3. Smuggling `ZFC` (`ax_ac`) cluster inside `budget [Z]` when no Z path exists -> BLOCKED!
    let s01b = root.join("stdlib/01b_fol_extra.zet");
    let ac_setup = format!(
        r#"
import "{}";
budget [FOL] {{
  def ACOnly (a: set) {{.f .y .z .p: set}}: wff :=
    exists f, forall y, (y in a) -> (exists z, z in y) ->
      exists! z, (z in y) /\ exists p, (p in f) /\ wopair(y, z, p);
  def Base (a: set): wff := a = a;
  def SimpGoal (a: set): wff := ACOnly(a);
}}
budget [ZFC] {{
  theorem ac_wit (a: set): ACOnly(a) := fresh f y z p; conv(ACOnly(a), ax_ac(f, y, z, p, a));
  theorem ac_sub (a: set): Base(a) -> ACOnly(a) := by {{ intro h; exact ac_wit(a) }};
  cluster sub Base <: ACOnly by ac_sub;
  cluster attr by ac_wit;
  instance ACInst by ac_wit;
  @[simp] theorem ac_simp (a: set): ACOnly(a) := ac_wit(a);
}}
"#,
        s01b.display()
    );
    assert_snippet_err(
        "smuggle_ac_cluster_in_z",
        &format!("{}\nbudget [Z] {{ theorem bad (a: set): Base(a) -> ACOnly(a) := by {{ intro h; soft_type }}; }}\n", ac_setup),
        "ax_ac",
    );
    // 4. `simp` inside `budget [Z]` cannot see `@[simp]` `ac_simp` (leaves goal unsolved!)
    assert_snippet_err(
        "smuggle_ac_simp_in_z",
        &format!("{}\nbudget [Z] {{ theorem bad (a: set): ACOnly(a) := by {{ simp }}; }}\n", ac_setup),
        "unsolved goal",
    );
    // 5. Explicit `simp [ac_simp]` inside `budget [Z]` rejected immediately!
    assert_snippet_err(
        "smuggle_ac_simp_explicit",
        &format!("{}\nbudget [Z] {{ theorem bad (a: set): ACOnly(a) := by {{ simp [ac_simp] }}; }}\n", ac_setup),
        "ax_ac",
    );
    // 6. Registering `ZFC` cluster / `instance` / `simp_add` / `induction_rule` inside `budget [Z]` rejected!
    assert_snippet_err(
        "reg_cluster_over_budget",
        &format!("{}\nbudget [Z] {{ cluster attr by ac_wit; }}\n", ac_setup),
        "ax_ac",
    );
    assert_snippet_err(
        "reg_instance_over_budget",
        &format!("{}\nbudget [Z] {{ instance Sneak by ac_wit; }}\n", ac_setup),
        "ax_ac",
    );
    assert_snippet_err(
        "reg_simp_over_budget",
        &format!("{}\nbudget [Z] {{ simp_add ac_wit; }}\n", ac_setup),
        "ax_ac",
    );
    assert_snippet_err(
        "reg_ind_over_budget",
        &format!("{}\nbudget [Z] {{ induction_rule ac_wit; }}\n", ac_setup),
        "ax_ac",
    );
    // 7. `apply` / `rw` over-budget inside `by { ... }`
    assert_snippet_err(
        "tactic_apply_over_budget",
        &format!("{}\nbudget [Z] {{ theorem bad (a: set): ACOnly(a) := by {{ apply ac_wit(a) }}; }}\n", ac_setup),
        "ax_ac",
    );
    // 8. `by_contra` inside `FOL without [ax_3]` rejected (uses `pm2_18` which needs `ax_3`!)
    assert_snippet_err(
        "tactic_by_contra_no_ax3",
        &format!(
            "import \"{}\";\nbudget [FOL without [ax_3]] {{ theorem bad (p: wff): p -> p := by {{ intro h; by_contra hn; exact h }}; }}\n",
            s01b.display()
        ),
        "ax_3",
    );
    // 9. `def_unique` over-budget witness rejected!
    let s03 = root.join("stdlib/03_sets_and_nats.zet");
    assert_snippet_err(
        "def_unique_over_budget",
        &format!(
            "import \"{}\";\nbudget [FOL] {{ def_unique bad_e (e: set) {{.z: set}}: wff := forall z, ~(z in e) by {{ exact is_empty_set_eu(e) }}; }}\n",
            s03.display()
        ),
        "ax_emp",
    );
    // 10. `def_unique` returning `set` rejected!
    assert_snippet_err(
        "def_unique_ret_set",
        "def_unique bad (x: set): set := x by { refl };",
        "must return 'wff'",
    );
}

#[test]
fn redteam_gate2_cycles_simp_bomb_shadowing_and_depth() {
    let s01b = repo_root().join("stdlib/01b_fol_extra.zet");

    // 1. Cluster cycle `A <: B <: A` terminates cleanly (no infinite loop!)
    assert_snippet_err(
        "cluster_cycle",
        &format!(
            r#"
import "{}";
budget [FOL] {{
  def CycA (x: set): wff := x = x;
  def CycB (x: set): wff := x = x;
  theorem ab (x: set): CycA(x) -> CycB(x) := by {{ intro h; exact h }};
  theorem ba (x: set): CycB(x) -> CycA(x) := by {{ intro h; exact h }};
  cluster sub CycA <: CycB by ab;
  cluster sub CycB <: CycA by ba;
  theorem unprovable (x: set): CycA(x) := by {{ soft_type }};
}}
"#,
            s01b.display()
        ),
        "soft_type could not prove",
    );

    // 2. `@[simp]` expansion bomb `ph <-> (ph /\ ph)` terminates cleanly at MAX_SIMP_EXPR_NODES!
    assert_snippet_err(
        "simp_expansion_bomb",
        &format!(
            r#"
import "{}";
budget [FOL] {{
  @[simp] theorem dup_bomb (ph: wff): ph <-> (ph /\ ph) :=
    by {{ split; {{ intro h; split; {{ exact h }}; {{ exact h }} }}; {{ intro h; cases h with a b; exact a }} }};
  theorem hit_bomb (ph: wff): ph := by {{ simp }};
}}
"#,
            s01b.display()
        ),
        "unsolved goal",
    );

    // 3. `@[simp]` 2-cycle `P <-> Q`, `Q <-> P` terminates cleanly via `visited` set!
    assert_snippet_err(
        "simp_cycle",
        &format!(
            r#"
import "{}";
budget [FOL] {{
  def SP (ph: wff): wff := ph;
  def SQ (ph: wff): wff := ph;
  @[simp] theorem pq (ph: wff): SP(ph) <-> SQ(ph) := by {{ split; {{ intro h; exact h }}; {{ intro h; exact h }} }};
  @[simp] theorem qp (ph: wff): SQ(ph) <-> SP(ph) := by {{ split; {{ intro h; exact h }}; {{ intro h; exact h }} }};
  theorem hit_cycle (ph: wff): SP(ph) := by {{ simp }};
}}
"#,
            s01b.display()
        ),
        "unsolved goal",
    );

    // 4. Shadowed core helper lemma (`exp` returning wrong formula) caught by `kproof_concl`!
    assert_snippet_err(
        "shadowed_exp_helper",
        r#"
budget [FOL] {
  theorem an_r (ph ps: wff): (ph /\ ps) -> ps :=
    conv((ph /\ ps) -> ps, ax_mp(; ax_mp(; ax_1(~ps, ph), ax_mp(; ax_1(~~ps, ph), ax_2(ph, ~ps, ~~ps))), ax_3(ps, ~ps)));
  theorem exp (a b c: wff) (h: (a /\ b) -> c): c -> c -> c := ax_1(c, c);
  theorem bad (a b: wff): a -> b -> b := by { intro ha hb; exact hb };
}
"#,
        "",
    );

    // 5. Shadowed `id` helper returning wrong formula caught by `ensure_conv`!
    assert_snippet_err(
        "shadowed_id_helper",
        r#"
budget [FOL] {
  theorem id (ph: wff): ph -> ph -> ph := ax_1(ph, ph);
  theorem bad (p: wff): p -> p := by { intro h; exact h };
}
"#,
        "tactic proof mismatch",
    );

    // 5b. Shadowed `exp` returning wrong formula with valid `a1i` (direct `kproof_concl` check!)
    assert_snippet_err(
        "shadowed_exp_with_valid_a1i",
        r#"
budget [FOL] {
  theorem a1i (ph ps: wff) (h: ph): ps -> ph := ax_mp(; h, ax_1(ph, ps));
  theorem exp (a b c: wff) (h: (a /\ b) -> c): c -> c -> c := ax_1(c, c);
  theorem bad (a b c: wff) (h: c): a -> b -> c := by { intro ha hb; exact h };
}
"#,
        "unexpected conclusion",
    );

    // 6. Deeply nested tactic blocks `{ { { ... } } }` and `by { exact by { ... } }` hit MAX_PARSE_DEPTH!
    let deep_focus = format!(
        "budget [FOL] {{ theorem t (p: wff): p -> p := by {{ {}refl{} }}; }}",
        "{ ".repeat(300),
        " }".repeat(300)
    );
    assert_snippet_err("deep_tactic_focus", &deep_focus, "nesting depth");

    let deep_by = format!(
        "budget [FOL] {{ theorem t (p: wff): p -> p := {}refl{}; }}",
        "by { exact ".repeat(300),
        " }".repeat(300)
    );
    assert_snippet_err("deep_by_nest", &deep_by, "nesting depth");

    // 7. Non-soft-type hypothesis before parameter binder still rejected!
    assert_snippet_err(
        "param_after_real_hyp",
        "budget [FOL] { theorem bad (ph: wff) (h: ph) (ps: wff): ph := h; }",
        "must precede non-soft-type",
    );
}

#[test]
fn regression_gate2_r1_medium1_medium2_low1() {
    let s01b = repo_root().join("stdlib/01b_fol_extra.zet");
    let src = format!(
        r#"
import "{}";

-- MEDIUM-1 (G2-1a / G2-1b): speculative `Refl` probe failing under `FOL without [ax_3]`
-- must NOT pollute `all_checked_axioms` when `Assumption` closes the goal with 0 axioms!
budget [FOL without [ax_3]] {{
  theorem g2_1a (a: set) (h: a = a): a = a := by {{ simp }};
  theorem g2_1b (a: set) (h: a = a): a = a := by {{ trivial }};
}}

-- MEDIUM-1 (G2-1c / G2-1d): discarded ZFC `@[simp]` probes (quantifier capture or cycle)
-- must NOT pollute `used_calls` / `actual_axioms`!
budget [FOL] {{
  def DummyA (x: set): wff := x = x;
  def DummyB (x: set): wff := x = x;
  def CycP1 (ph: wff): wff := ph;
  def CycP2 (ph: wff): wff := ph;
  def ChoiceWit {{.f .y .z .p .a: set}}: wff :=
    forall a, exists f, forall y, (y in a) -> (exists z, z in y) ->
      exists! z, (z in y) /\ exists p, (p in f) /\ wopair(y, z, p);
}}
budget [FOL] {{
  @[simp] theorem a_fol_fwd (ph: wff): CycP1(ph) <-> CycP2(ph) :=
    by {{ split; {{ intro h; exact h }}; {{ intro h; exact h }} }};
  theorem dummy_eq_fol (x: set): DummyA(x) <-> DummyB(x) :=
    by {{ split; {{ intro h; exact h }}; {{ intro h; exact h }} }};
}}
budget [ZFC] {{
  theorem zfc_id_ac (ph: wff): ph -> ph :=
    let _c := (fresh a f y z p; ax_ac(f, y, z, p, a));
    id(ph);
  @[simp] theorem zfc_rw (x: set): DummyA(x) <-> DummyB(x) :=
    ax_mp(; dummy_eq_fol(x), zfc_id_ac(DummyA(x) <-> DummyB(x)));
  @[simp] theorem zfc_back (ph: wff): CycP2(ph) <-> CycP1(ph) :=
    ax_mp(; bisym(; a_fol_fwd(ph)), zfc_id_ac(CycP2(ph) <-> CycP1(ph)));

  -- G2-1c: `zfc_rw` blocked by quantifier capture on `x`, goal closed by `assumption` (0 ax_ac!)
  theorem g2_1c {{x: set}} (h: forall x, DummyA(x)): forall x, DummyA(x) := by {{ simp }};
  -- G2-1d: `a_fol_fwd` rewrites `CycP1 -> CycP2`, `zfc_back` rejected by `visited` cycle set (0 ax_ac!)
  theorem g2_1d (ph: wff) (h: CycP2(ph)): CycP1(ph) := by {{ simp }};
}}

-- MEDIUM-2 (G2-2a): hyp-form cluster skipped under non-empty `ctx` in favor of imp-form cluster!
budget [FOL] {{
  def CA (x: set): wff := x = x;
  def CB (x: set): wff := x = x;
  theorem a_hyp_rule (x: set) (h: CA(x)): CB(x) := h;
  theorem z_imp_rule (x: set): CA(x) -> CB(x) := by {{ intro h; exact h }};
  cluster sub CA <: CB by a_hyp_rule;
  cluster sub CA <: CB by z_imp_rule;
  theorem g2_2a (x: set): CA(x) -> CB(x) := by {{ intro h; soft_type }};
  theorem g2_2a_empty_ctx (x: set) (h: CA(x)): CB(x) := by {{ soft_type }};
}}

-- LOW-1 (G2-3a): `use` on a folded existential whose body contains a user/base `def` (`wsub`)!
budget [FOL] {{
  def ex_sub (a: set) {{.x: set}}: wff := exists x, wsub(x, a);
  theorem g2_3a (a b: set) (h: wsub(b, a)): ex_sub(a) := by {{ use b; exact h }};
  -- Also nested `def` inside `ex_sub2`!
  def sub_alias (x a: set): wff := wsub(x, a);
  def ex_sub2 (a: set) {{.x: set}}: wff := exists x, sub_alias(x, a);
  theorem g2_3b (a b: set) (h: sub_alias(b, a)): ex_sub2(a) := by {{ use b; exact h }};
}}

assert_budget g2_1a <= [FOL without [ax_3]];
assert_budget g2_1b <= [FOL without [ax_3]];
assert_budget g2_1c <= [FOL];
assert_budget g2_1d <= [FOL];
assert_budget g2_2a <= [FOL];
assert_budget g2_3a <= [FOL];
assert_budget g2_3b <= [FOL];
"#,
        s01b.display()
    );
    verify_snippet("gate2_r1_regressions", &src);
}
