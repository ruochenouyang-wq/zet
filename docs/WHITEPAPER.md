# Zet: Strength-Budgeted Soft-Typed First-Order Set Theory on a Zero-Trust MM0 Kernel

**Version**: `0.4.0` (Gate 4 Release) · **Implementation**: Zero-dependency `std`-only Rust · **Backend**: Pinned `digama0/mm0` (`mm0-c @ d2ba6e7d`) + independent binary `.mmb` auditor

---

## Abstract

Most interactive theorem provers treat foundational axiom strength as a *post-hoc diagnostic* (such as `#print axioms` in Lean 4 or `$j avoids` / usage inspection in Metamath). Consequently, automation—typeclass search, simplification lemmas, or subtyping coercion chains—can silently import stronger axioms (such as Choice, Replacement, or Foundation) than a theorem actually requires. **Zet** (`.zet`) elevates *axiom-strength budgeting* into a first-class elaboration discipline for single-sorted first-order set theory. Built in zero-dependency `std`-only Rust (zero external crates, zero `HashMap`/`HashSet` for deterministic output), Zet compiles every proof to a standard Metamath Zero specification (`.mm0`), binary proof stream (`.mmb`), and per-theorem axiom manifest (`.budget.json`), independently checked by a mandatory **Dual-Oracle** pipeline: (1) official read-only upstream `mm0-c` for logical soundness, and (2) a standalone 705-line Python bytecode auditor (`tools/audit_mmb_axioms.py`) for frozen-prefix integrity, binary axiom-closure compliance, and a dual-layer `ret_deps == 0` guard closing an upstream open-definition soundness defect we encountered in `mm0-c @ d2ba6e7d`. Our curated `StdSet` showcase (`183` conservative definitions, `405` theorems, `0` `sorry`, `0` post-base axioms) exercises all nine tiers of our monotonic lattice (`FOL` through `TG`), including true-inclusion `ℕ ⊆ ℤ ⊆ ℚ` definitions and core algebraic laws proved strictly inside Zermelo set theory `Z` (without Foundation, Replacement, or Choice). On an Apple M5 Pro, `mm0-c` verifies all `405` theorems (`763,349` B `.mmb`) in a median of `4.36 ms`, `audit_mmb_axioms.py` completes in `76.93 ms`, warm `zet verify --cache-dir` (re-running both oracles) takes `100.68 ms`, and cold end-to-end `zet verify` takes `1,340.21 ms`—well below our `2,000 ms` Gate 4 target.

---

## 1. Motivation & Core Thesis

Two recurring frictions appear in formalized mathematics when tracking foundational strength:

1. **Silent axiom inflation during elaboration**: Even when a proof assistant can *report* which axioms a finished theorem used, its elaboration engine typically selects lemmas and coercions without regard to an axiom ceiling. Worse, in dependent type theory (such as Lean 4), a single invocation of classical excluded middle (`Classical.em`) records `Classical.choice` via Diaconescu's theorem, conflating classical propositional logic with set-theoretic choice, while `Prop`/`Type` universes do not directly separate weak set theories such as `BST`, `Z`, `Z_Reg`, `ZF`, and `ZFC`.
2. **Replacement-coupled set-theory bases**: Compact ZFC axiomatizations (for example `vendor/mm0/examples/set.mm0`, which omits primitive Empty Set, Pairing, and Separation and derives them from `ax_rep`) maximize parsimony at the expense of making Zermelo set theory `Z` (`ZFC − Reg − Rep − AC`) invisible: every use of `∅`, `{a, b}`, or `{x ∈ a | φ}` pulls in `ax_rep`.

Zet's **core thesis** is narrower and complementary to general-purpose proof assistants:
> Represent axiom strength as an exact bitmask over a 27-axiom independent basis, filter *all* soft-type clusters, algebraic structure instances, `@[simp]` rewrites, and proof-producing tactics against the active `budget [...]` *during* elaboration (preferring weakest-footprint derivations deterministically), and verify the resulting proof artifact independently outside the compiler from raw MMB bytecode.

Zet is designed as a disciplined research prototype and companion to post-hoc auditing tools (such as our separate Lean 4 plugin `lean-strength-audit v0.4.0`), **not** as a replacement for mature, library-rich ecosystems like Lean 4/Mathlib, Isabelle, or Metamath `set.mm`.

---

## 2. Independent 27-Axiom Specification (`spec/zet_zfc.mm0`)

`spec/zet_zfc.mm0` (`133` lines, `6,896` bytes, SHA-256 `7dae7fd5919599c5596c506bcf6d79e9330c589f5ce8dc90d4a7c854d79d7469`) defines a single-sorted first-order set theory (`pure sort set`, `strict provable sort wff`) with `19` base terms/definitions and `27` primitive axioms (`14` FOL + `13` set/large-cardinal), partitioned into nine strictly monotonic named tiers:

| Tier | Total Axioms | Newly Added Primitive Axioms | Role |
|---|---:|---|---|
| `FOL` | 14 | `ax_1`–`ax_3`, `ax_mp`, `ax_gen`, `ax_4`–`ax_12` | Classical first-order logic with `=s`, `es.` |
| `BST` | 20 | `ax_ext`, `ax_emp`, `ax_pair`, `ax_un`, `ax_pow`, `ax_sep` | Basic / finite set theory (no Infinity) |
| `Z` | 21 | `ax_inf` | Zermelo set theory (no `Reg`, `Rep`, `AC`) |
| `Z_Reg` | 22 | `ax_reg` | Zermelo + Foundation |
| `ZF` | 23 | `ax_rep` | Zermelo–Fraenkel (no `AC`) |
| `ZFC` | 24 | `ax_ac` | Full ZFC (Kuratowski ordered-pair choice function) |
| `Inacc1` | 25 | `ax_inacc1` | 1 infinite Grothendieck universe (`wgroth u`) |
| `Inacc2` | 26 | `ax_inacc2` | 2 nested Grothendieck universes (`u ∈ v`) |
| `TG` | 27 | `ax_tg` | Tarski–Grothendieck (`∀a ∃u. a ∈ u ∧ wgroth u`) |

Every budget is an exact 27-bit mask (`src/budget.rs`), supporting both named profiles (`budget [Z]`), explicit axiom lists (`budget [ax_sep]`), additive extensions (`budget [Z + [ax_ac]]`), and orthogonal exclusions including FOL axioms (`budget [FOL without [ax_3]]`). When any FOL axiom is excluded, `BudgetMask::to_manifest_json()` emits the structured form `{"base": "FOL", "add": [...], "without": [...]}` so Oracle 2 enforces FOL exclusions rather than unioning plain lists with `FOL`.

**Monotonic anti-smuggling**: Nested `budget [...] { ... }` blocks may only tighten monotonically (`inner ⊆ outer`). Dead `let` bindings inside proofs are still checked against `active_budget`. Post-base `axiom`, `sort`, `term`, `input`, and `output` declarations are forbidden by both the compiler and Oracle 2. `assert_budget name <= [...];` statically checks the theorem's actual axiom closure *and* intersects its `declared_budget` in the emitted `.budget.json` manifest so Oracle 2 independently verifies the tightened bound.

---

## 3. Strength-Budgeted Soft-Type Calculus (`SB-STC`)

In Zet, every mathematical object has kernel sort `set`. Soft types (`src/soft_type.rs`) are unary or parametric conservative predicates returning `wff` (e.g., `soft_type Nat := is_nat;`, `soft_type Int := is_int;`, `soft_type Rat := is_rat;`), with binder sugar `(n: Nat)` expanding to `(n: set)` plus hypothesis `(_st_n: is_nat(n))`.

The elaboration judgment has the form:
$$\Gamma \vdash_B t : \tau \;\rightsquigarrow\; \pi \quad \text{with} \quad \mathrm{Ax}(\pi) \subseteq B$$
where $\pi$ is an explicit kernel proof term. Every registered rule—`cluster sub`, `cluster term`, `cluster attr`, `instance`, `@[simp]` / `simp_add`, and `induction_rule`—stores the **verified** transitive axiom bitmask $\beta$ of its backing theorem, never a user-supplied annotation.

1. **Strict pre-filtering**: Rules with $\beta \not\subseteq B$ are excluded *before* search begins. Under non-empty introduced tactic contexts (`!ctx.is_empty()`), hypothesis-form rules (with MM0 `>` hypotheses rather than `->` implications) are also skipped (`allow_hyp_form = ctx.is_empty()`) so Hilbert-style deduction stays sound.
2. **Weakest-footprint branch-and-bound**: Valid derivations are ranked deterministically by `(strength_rank(mask), step_count, rule_path)`, where `strength_rank(mask) = (minimal_tier_index, popcount(mask), mask)` is monotone (`rank(a) ≤ rank(a | b)`). Thus, as demonstrated in `stdlib/05_tagged_structures_and_budget_demo.zet`, a 2-hop `Z` derivation automatically beats a 1-hop `ZFC` derivation (even when registered and sorted first) inside a `budget [ZFC]` block, and `@[simp]` prefers `z_simp_z` over `a_simp_zfc`.
3. **Bounded termination**: Search uses explicit cycle detection (`visiting` over totally ordered `ExprKey`), `MAX_SEARCH_DEPTH = 6`, and `MAX_EXPANSIONS = 2048`. All maps and sets are `BTreeMap`/`BTreeSet`.
4. **Conservative `def_unique`**: Because post-base axioms are disallowed, `def_unique name <params>: wff := <body> by <proof>;` emits a conservative relational `def name` paired with a proven theorem `<name>_eu : ∃! ...`. Any downstream proof eliminating uniqueness must invoke `<name>_eu` in the `.mmb` stream, ensuring its axiom footprint propagates transparently into Oracle 2.
5. **Tagged-map algebraic structures**: Following Metamath `set.mm`'s extensible-structure encoding, structures map fixed natural-number field tags (`0 = CARRIER`, `1 = ADD`, `2 = MUL`, `3 = ZERO`, `4 = ONE`) to fields, enabling diamond inheritance (`CommSemiring` inheriting `AddMonoid` and `MulMonoid` with shared `TAG_CARRIER = 0`) without coercion conflicts.

---

## 4. LCF Tactic Engine & Bounded Proof-Producing Automation

Zet's tactic engine (`src/tactic.rs`) compiles `by { ... }`, `calc { ... }`, and `by_cluster` into Hilbert-style kernel proofs (`KProof`) representing `|- target` (empty context) or `|- (((A₁ ∧ A₂) ∧ …) ∧ Aₖ) → target` (non-empty context). Every single emitted `KProof::Apply` passes through `TacEnv::mk_apply_id`, enforcing sorts, bound/disjoint-variable constraints, hypothesis convertibility (`solve_conv`), and `actual_axioms ⊆ budget`. All speculative probes execute under `TacSnapshot` rollback (`vars.len()`, `next_bv`, `next_let_slot`, `used_calls`, `all_checked_axioms`, and `recorder_len`) so failed probes never leak axioms into a theorem's footprint.

In `v0.3.0`, three bounded proof-producing automation tactics were added in a separate module (`src/tactic_auto.rs`), keeping the TCB unchanged:
- **`eq_chain` (`congr`)**: Undirected shortest-path BFS (`MAX_EQ_NODES = 256`, `MAX_EQ_EDGES = 512`) over local equality hypotheses emitting `eqid`/`eqcom`/`eqtri`/`eqtrd`, plus congruence lifting for membership (`x in s` via `eq_wel_l`/`eq_wel_r` + `mpbi`/`mpbid`) and known stdlib predicates (`is_zero`, `is_nat`, `is_omega`, `wsucc`, `is_nat_add`).
- **`arith` (`omega_arith`)**: First attempts pure-local `eq_chain` so goals solvable in `FOL` never pull in `ax_ext` (verified by `auto_arith_fol_no_bloat <= [FOL]`). Next, builds a **lazy-recipe** equality graph (`MAX_CC_ROUNDS = 4`) augmented with `zero_unique`, `omega_unique`, and `succ_unique` only when those lemmas are in scope and within `budget`; `EqRecipe::SuccUnique` records `max_edge_idx` (strictly decreasing on recursive proof emission), guaranteeing well-founded acyclicity. Finally, performs bounded recursive evaluation (`MAX_ARITH_ADD_DEPTH = 8`) of `is_nat_add` via `nat_add_zero`, `nat_zero_add` (empty `ctx` only), and `nat_add_succ_eq`, followed by a `soft_type` fallback.
- **`tauto`**: Bounded propositional and equality solver (`MAX_TAUTO_DEPTH = 6`, `MAX_TAUTO_NODES = 128`) combining `refl`, `assumption`, `contradiction`, `eq_chain`, `soft_type`, `intro`, `split`, `cases` (with duplicate-formula and shadowing guards), `left`/`right`, and one-shot `by_contra` (automatically rejected when `ax_3` is excluded from `budget`).

---

## 5. Dual-Oracle Zero-Trust Verification & Upstream `mm0-c` Finding

### 5.1 Trusted Computing Base (TCB)
The entire Rust compiler (`src/*.rs`), incremental cache, tactic engine, LSP server, and VS Code extension sit **outside** the TCB. The TCB consists solely of:
1. `spec/zet_zfc.mm0` — `133` lines (`6,896` B), SHA-256 locked in `spec/zet_zfc.sha256`.
2. `vendor/mm0/mm0-c` — `2,857` C lines compiled to `tools/mm0-c` (`100,456` B, Oracle 1, pinned read-only at `digama0/mm0 @ d2ba6e7d019bdd6134dd89b477becb7fc6e71e43`).
3. `tools/audit_mmb_axioms.py` — `705` Python lines (`30,253` B, Oracle 2, SHA-256 `a7fb984e9854f8fa116e8d69c6a8df033d7261d9b21a68754a06eec47346ea13`), executing on the host Python 3 interpreter (Python `3.15.2` on our benchmark host).

### 5.2 Upstream `mm0-c @ d2ba6e7d` Open-`def` `ret_deps != 0` Closure
During Gate 1 independent QA red-teaming, an adversarial open `def` carrying an escaping bound-variable dependency (`ret_deps != 0`) bypassed disjoint-variable checking in `vendor/mm0/mm0-c/verifier.c` (lines 446–462, where `Thm` mode skips bound-argument and `ret_deps` propagation into `V(e)`), allowing `theorem prove_false (ph: wff): ph` to be accepted with `mm0-c` exit code `0`. We also noted `load_args` (line 182) uses a `u16` counter `i < num_args`, which loops if `nargs == 65535`.

Rather than patching read-only `vendor/mm0/`, we neutralized both via a **dual-layer lock**:
- **Compiler layer (`src/env.rs`)**: `add_def` rejects `ret_deps != 0` and caps `params.len() <= 256`; `expr_thm_deps` propagates `ret_deps`.
- **Oracle 2 layer (`tools/audit_mmb_axioms.py`, L369–401)**: Independently inspects every entry `0..num_terms` in the raw MMB term table (including `STMT_LOCAL_DEF`), rejecting `(ret_word & ((1 << 56) - 1)) != 0` (covering bits `0..55`), `nargs >= 65535`, misaligned/out-of-bounds `pdata`, and sort/bound-bit mismatches. With `ret_deps == 0` globally enforced, `FV(e) ⊆ V_c(e)` holds by structural induction on terms.

Note that this closure relies on running **both** Oracle 1 and Oracle 2 (`zet verify`), not `mm0-c` alone on untrusted third-party `.mmb` files.

### 5.3 Tamper-Resistant Incremental Cache & `verify` vs `build` Semantics
`src/cache.rs` implements pure-Rust FIPS 180-4 SHA-256 and `zet-cache-v2`. Cache keys hash the format tag, `CARGO_PKG_VERSION`, `spec/zet_zfc.mm0`, `spec/zet_zfc.sha256`, `tools/mm0-c`, `tools/audit_mmb_axioms.py`, `current_exe()`, length-prefixed canonical entry path, and sorted `(len, path, sha256)` of all transitively imported `.zet` files. Artifacts (`.mm0`, `.mmb`, `.budget.json`) are written before `<key>.meta.json` (which records `key` to prevent cross-key substitution) is committed atomically via `tmp.<pid>.<seq>` + `rename`. On lookup, any missing file, parse error, or SHA-256 mismatch evicts the entire entry and triggers a cold build.

**Critical security distinction**:
- `zet build [--cache-dir]` compiles or restores `.mm0`/`.mmb`/`.budget.json` **without** invoking `mm0-c` or `audit_mmb_axioms.py` (so an attacker with write access to the cache directory who forges *both* `.mmb` and `.meta.json` would not be caught by `zet build` alone).
- **`zet verify [--cache-dir]` is the sole zero-trust certification entrypoint**: even on a warm cache hit, it **always** executes both `tools/mm0-c` and `tools/audit_mmb_axioms.py` on the restored artifacts, and immediately evicts the cache entry if either oracle rejects it.

---

## 6. IDE & Developer Experience (`zet lsp` & `editors/zet-vscode/`)

- **Rust LSP 3.17 server (`src/lsp.rs`, `1,158` lines)**: Zero-dependency JSON-RPC 2.0 over stdio using strict UTF-8 `Content-Length` framing (`16 MiB` max body, `8 KiB` max header line, `64` max headers, rejecting missing/negative/conflicting lengths, never emitting stray bytes to `stdout`). Supports full lifecycle error codes (`-32002`, `-32600`, `-32601`, `-32700`, exit `0` after `shutdown` else `1`), `didOpen`/`didChange` (full sync `1`)/`didSave`/`didClose` with cross-document unsaved overlay propagation (including symlinked parent-directory ancestor canonicalization in `normalize_path` and refresh on `didClose`), red error and yellow `over-provisioned-budget` diagnostics, `hover` (theorems, axioms, defs, soft-type aliases, local soft-type binders, budget profiles), `documentSymbol` (guaranteed `range.start ≤ selectionRange.start ≤ selectionRange.end ≤ range.end`), prefix-filtered `completion`, and custom `zet/goalState` (fed by `GoalRecorder` snapshots) and `zet/budgetMeter` endpoints. Columns are converted safely between lexer UTF-8 byte offsets and LSP 3.17 UTF-16 code units (including mid-surrogate-pair probes).
- **VS Code extension (`editors/zet-vscode/`)**: Zero-`npm`-runtime-dependency extension using raw Node `Buffer` byte-length framing, TextMate grammar (`--` line comments only, matching `src/lexer.rs` 1:1), status bar tier badge, `Zet: Verify Active File (Dual-Oracle)`, and a live **Zet InfoView** Webview configured with `enableScripts: false`, strict CSP (`default-src 'none'; style-src 'unsafe-inline';`), and HTML escaping (`escapeHtml`).
- **Verification scope caveat**: `editors/zet-vscode/` has been verified via static audit, `node --check`, mocked Node.js harnesses (XSS payload escaping, CSP, split 4-byte UTF-8 Buffer framing, and strict `DocumentSymbol` containment across all 7 Gate 3 stdlib files / 457 symbols), and offline `.vsix` manifest/archive validation (`tools/check_vsix_package.py`). It has **not yet** been validated via a recorded live VS Code desktop GUI smoke test or published through `vsce`.

---

## 7. Curated `StdSet` Library & Exact Scope Boundaries

Running `zet verify stdlib/stdset.zet` certifies `183` conservative definitions and `405` public theorems across `10` modules (`01_fol` through `08_stdset_mul_rat` + `stdset` umbrella), with `0` `sorry` and `0` non-whitelist axioms. Modules `01`–`06` remain byte-for-byte frozen from Gates 1–3.

### 7.1 Representative Verified Axiom Footprints (Oracle 2 Binary Audit)

| Theorem | Minimal Tier | Exact Set Axioms (Oracle 2) | Total Axioms | Module |
|---|---|---|---:|---|
| `opair_fst_eq`, `opair_snd_eq` | `FOL` | *(pure FOL)* | 12 | `04`, `07` |
| `peano_zero_not_succ`, `int_neg_invol`, `rat_neg_invol` | `FOL` | *(pure FOL)* | 11, 10, 10 | `04`, `07` |
| `nat_is_rat_zero_coercion`, `auto_arith_fol_no_bloat` | `FOL` | *(pure FOL)* | 4, 9 | `04`, `06` |
| `cantor_diagonal`, `cantor_no_surjection`, `russell_no_universal_set` | `BST` | `ax_sep` | 12, 12, 13 | `02`, `07` |
| `cantor_powerset` | `BST` | `ax_pow`, `ax_sep` | 13 | `02` |
| `bin_union_comm`, `bin_inter_comm`, `opair_unique` | `BST` | `ax_ext` | 11, 11, 12 | `07` |
| `peano_succ_inj`, `nat_add_total` | `Z` | `ax_emp`, `ax_ext`, `ax_inf`, `ax_pair`, `ax_sep`, `ax_un` *(no `ax_pow`)* | 18 | `07` |
| `nat_add_succ_l`, `nat_add_zero_inv` | `Z` | `ax_ext`, `ax_inf`, `ax_pair`, `ax_pow`, `ax_sep` | 17 | `07` |
| `nat_zero_mul` | `Z` | `ax_ext`, `ax_inf`, `ax_pair`, `ax_sep`, `ax_un` *(no `ax_pow`)* | 17 | `08` |
| `nat_irrefl`, `nat_int_disjoint`, `int_frac_disjoint` | `Z` | `ax_emp`, `ax_ext`, `ax_inf`, `ax_pair`, `ax_sep`, `ax_un` *(no `ax_pow`)* | 18 | `04` |
| `nat_add_comm`, `nat_add_unique`, `nat_add_assoc` | `Z` | `ax_emp`, `ax_ext`, `ax_inf`, `ax_pair`, `ax_pow`, `ax_sep`, `ax_un` | 19 | `07`, `08` |
| `nat_mul_comm`, `int_add_comm`, `int_mul_comm`, `rat_add_comm` | `Z` | `ax_emp`, `ax_ext`, `ax_inf`, `ax_pair`, `ax_pow`, `ax_sep`, `ax_un` | 19 | `07`, `08` |
| `int_add_zero_r`, `int_add_neg_r`, `int_neg_unique`, `rat_neg_total` | `Z` | `ax_emp`, `ax_ext`, `ax_inf`, `ax_pair`, `ax_sep`, `ax_un` | 18 | `07` |
| `set_no_self_mem`, `set_no_two_cycle` | `Z_Reg` | `ax_pair`, `ax_reg` | 14 | `07` |
| `rep_image_exists` | `ZF` | `ax_rep` | 1 | `07` |
| `zfc_choice_fn_exists` | `ZFC` *(exact: `FOL + [ax_ac]`)* | `ax_ac` *(no `ax_reg`, `ax_rep`)* | 1 | `07` |
| `inacc1_universe_exists` | `Inacc1` | `ax_inacc1` | 1 | `05` |
| `inacc2_nested_universes_exist` | `Inacc2` | `ax_inacc2` | 1 | `07` |
| `tg_universe_above_exists` | `TG` | `ax_tg` | 1 | `07` |

*(For exact per-theorem counts across all 405 theorems, run `./target/release/zet audit stdlib/stdset.zet`.)*

### 7.2 Honest Scope of `ℕ ⊆ ℤ ⊆ ℚ` (Proved vs. Deferred)
In `04_numbers_hierarchy.zet`, `ℤ = ℕ ∪ {(ω, k) | k ∈ ℕ}` and `ℚ = ℤ ∪ {(P(ω), (p, q)) | p ∈ ℤ, q ≥ 2, gcd(|p|, q) = 1}`, giving literal set inclusion `ℕ ⊆ ℤ ⊆ ℚ` with disjointness proved without `ax_reg`.
- **Proved in `v0.4.0` (all `⊆ Z`)**: `ℕ` Peano `zero_not_succ`, `succ_inj`, `nat_irrefl`, `nat_add` (`zero`, `zero_add`, `succ`, `succ_l`, `total`, `zero_inv`, `succ_inv`, `unique`, `comm`, `assoc`), `nat_mul` (`zero`, `zero_mul`, `succ`, `succ_l`, `one_r`, `comm`); `ℤ` `int_neg` (`closed`, `invol`, `total`, `unique`, `preserves_abs`), `int_add` (`closed`, `extends_nat`, `comm`, `zero_r`, `zero_l`, `neg_r`, `neg_l`), `int_mul` (`comm`); `ℚ` `rat_neg` (`closed`, `invol`, `total`), `rat_add` (`closed`, `extends_int`, full cross-multiplied `comm`), and zero-coercion lifts (`nat_is_rat_zero_coercion`, `zero_add_nat_in_rat`, `int_add_zero_in_rat`, `int_add_neg_in_rat`).
- **Explicitly deferred (not proved in `v0.4.0`)**: `nat_mul` totality/uniqueness/associativity/distributivity; `int_add` totality/uniqueness/associativity; `int_mul` totality/uniqueness/associativity/distributivity; `rat_add_zero_r` on non-integer fractions; `gcd`-based Euclidean reduction for `rat_add` totality/uniqueness/associativity; `rat_mul` and multiplicative inverses; and real numbers `ℝ`.

---

## 8. Reproducible Benchmarks

All numbers below were measured on the same machine (`macOS 27.2.1`, `Apple M5 Pro`, `24 GiB` RAM, `Apple clang 21.0.0`, `cargo 1.100.1`, `Python 3.15.2`, `Lean 4.36.0` invoked via its direct toolchain binary rather than the `elan` proxy) using `python3 benchmarks/run_benchmarks.py --runs 5 --warmup 1` (full raw JSON in `benchmarks/results.json`, report in `benchmarks/BENCHMARK_REPORT.md`).

### 8.1 Zet `v0.4.0` Verification Timings (median of 5 runs)

| Module | Defs | Thms | `.mmb` (B) | Cold `zet verify` | Warm `zet verify` | Oracle 1 (`mm0-c`) | Oracle 2 (`audit`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `01_fol` | 0 | 80 | 11,554 | 44.71 ms | 42.84 ms | 2.32 ms | 27.24 ms |
| `02_cantor` | 8 | 88 | 14,787 | 45.65 ms | 43.31 ms | 2.58 ms | 27.59 ms |
| `05_tagged_structures_and_budget_demo` | 115 | 276 | 148,471 | 131.65 ms | 56.36 ms | 2.88 ms | 37.85 ms |
| `06_auto_demo` | 93 | 267 | 146,785 | 130.20 ms | 56.09 ms | 2.86 ms | 37.39 ms |
| `stdset` | 183 | 405 | 763,349 | 1,340.21 ms | 100.68 ms | 4.36 ms | 76.93 ms |

Notice that `mm0-c` verifies `763,349` bytes of `.mmb` bytecode (`405` theorems) in **`4.36 ms`**, while the bulk of cold `stdset` time (`~1.24 s`) lies in unoptimized Rust tactic elaboration and left-nested `pack_ctx` MMB emission for the deepest proofs in `07`/`08` (an obvious engineering target for future optimization outside the TCB).

### 8.2 Lean 4 Reference Tasks & Axiom-Observability Contrast
Three small self-contained Lean 4.36.0 files (`benchmarks/lean4/`, 14–29 lines each, importing only Lean's bundled precompiled core, no Mathlib) took medians of `146.00 ms` (`bench_cantor.lean`), `147.58 ms` (`bench_numbers.lean`), and `144.12 ms` (`bench_sets_peano.lean`) for cold `lean <file>` invocation (dominated by process/core startup). These times are **not** a 1:1 throughput comparison with Zet because Lean 4 checks a different logic (CIC) against precompiled `.olean` libraries in-process rather than verifying standalone FOL `.mmb` bytecode across two subprocesses. The qualitative contrast observed via `#print axioms` matches our motivation:
- `cantor_classical` and `classical_em_b` both report `[propext, Classical.choice, Quot.sound]`, whereas `cantor_no_choice` reports no axioms and `choice_witness` reports `[Classical.choice]`.
- `nat_to_int_add` requires explicit coercion `Int.ofNat` (`Int.natCast_add`), whereas `nat_is_rat_zero_coercion` in Zet holds by literal predicate inclusion.
- On disk, Lean 4's `libleanshared.dylib` is `174.7 MiB` (`183,162,704` B), which bundles Lean's entire compiler, elaborator, tactic engine, LSP, runtime, and kernel—so it must **not** be conflated with Lean's kernel-only C++ codebase when juxtaposed with standalone `tools/mm0-c` (`100,456` B) and `tools/audit_mmb_axioms.py` (`30,253` B on Python 3).

### 8.3 Metamath / `set.mm` Comparison (Spec-Only, No Fabricated Timings)
Neither the `metamath` CLI nor `set.mm` is installed on the benchmark host; accordingly, we report **zero Metamath runtime numbers**. Direct inspection of pinned `vendor/mm0/examples/set.mm0` (`100` lines, `4,111` B, `24` primitive axioms) confirms it omits `ax_emp`, `ax_pair`, and `ax_sep`, encodes `ax_ac` via an unordered witness, adds `sort class` (`ax_8b`, `ax_clab`), and omits `ax_inacc1`/`ax_inacc2`/`ax_tg`, whereas `spec/zet_zfc.mm0` keeps those axioms independent to expose the 9-tier lattice.

---

## 9. Related Work & Explicit Originality Boundaries

To keep originality claims strictly grounded:
- **MM0 / `mm0-c`** (Carneiro, *Metamath Zero: Designing a Theorem Prover Prover*): Zet reuses MM0 and `mm0-c` directly as a read-only zero-trust backend and claims no originality for the MM0 logic or MMB format. Our concrete upstream contribution is solely the empirical finding and dual-layer mitigation of the `ret_deps != 0` check in `mm0-c @ d2ba6e7d` (`verifier.c` L446–462).
- **Metamath / `set.mm`** (Megill & Wheeler): Pioneered ultra-compact axiomatic set-theory verification, extensible keyed-map structures, and post-hoc axiom-usage inspection. Zet adopts the keyed-map pattern directly and differs by making strength budgets active *during* elaboration on an independent 27-axiom basis.
- **Mizar** (Trybulec): Pioneered soft types (modes/attributes) and cluster registrations over Tarski–Grothendieck set theory. Zet draws directly on Mizar's cluster taxonomy (`sub`, `term`, `attr`), indexing each cluster by an exact MM0-verified axiom bitmask over a 9-tier lattice rather than fixed TG.
- **Isabelle/ZF & Isabelle/Set** (Paulson; Krauss, Chen & Kappelmann): Isabelle/Set develops predicate-based soft types over higher-order Tarski–Grothendieck set theory inside Isabelle. Zet applies the soft-type-as-predicate idea to a standalone single-sorted FOL compiler with elaboration-time axiom-budget filtering and weakest-footprint selection.
- **LISA** (Guilloud, Gambhir & Kunčak, ITP 2023): A modern Scala 3 proof assistant for schematic single-sorted FOL with orthologic kernel reasoning, certified superposition proving, and axiomatic set theory. Zet does not replicate LISA's orthologic kernel, superposition prover, or Scala 3 embedding; it differs by compiling via zero-dependency Rust to external MM0/MMB Dual-Oracle verification with elaboration-time strength budgeting.
- **Lean 4** (de Moura & Ullrich, CADE-28, 2021): A mature dependent-type-theoretic proof assistant and programming language with post-hoc `#print axioms` and Mathlib. Zet operates in a separate foundational niche (first-order set theory with weak-subsystem isolation) and complements our post-hoc Lean 4 plugin `lean-strength-audit`.

---

## 10. Limitations & Future Work

1. **Cold compilation throughput on deep tactic proofs**: `stdset` cold `zet verify` is `1.34 s` (`1.24 s` elaboration/emission vs `0.08 s` Dual-Oracle) because `pack_ctx` creates left-nested conjunction trees inside large tactic blocks. Switching to balanced/cached context packaging (or structural DAG `KExpr` hash-consing) would reduce both cold time and `.mmb` size.
2. **Oracle 2 interpreter dependency**: `tools/audit_mmb_axioms.py` runs on Python 3 (`76.93 ms` vs `4.36 ms` for `mm0-c`). A minimal standalone C or formally verified MMB auditor could remove Python from the runtime TCB and reduce warm verification to `< 10 ms`.
3. **Remaining `StdSet` algebra**: Complete ring/field laws for `ℤ` and `ℚ` (Section 7.2) and higher set-theoretic topics (ordinals, cardinals, Zorn's lemma in `ZFC`) remain future work.
4. **Live VS Code GUI smoke test & incremental LSP sync**: Record a live desktop VS Code host smoke test, package with official `vsce`, and optionally add incremental `textDocument/didChange` and persistent LSP caching.
