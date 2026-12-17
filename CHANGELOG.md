# Changelog

All notable changes to **Zet** are documented in this file. Every released gate passed independent QA / Red-Team (0 High / 0 Medium / 0 Low) and independent white-box Reviewer sign-off with zero drift on frozen TCB baselines.

## [0.4.0] — Gate 4 (StdSet, Reproducible Benchmarks, Whitepaper & Release Readiness)
- **Curated `StdSet` showcase library** (183 conservative defs, 405 theorems total; 0 `sorry`, 0 external axioms; Gate 1/2/3 modules `01`–`06` untouched with 0-byte drift):
  - `stdlib/07_stdset_algebra.zet`: Kuratowski second-projection injectivity (`opair_snd_eq`, `FOL`), Boolean set algebra (`wbin_union`, `wbin_inter`, `wset_diff`, constructors/commutativity/idempotence in `BST`), Russell's no-universal-set (`russell_no_universal_set`, `FOL + ax_sep`), Peano zero-not-successor (`FOL`) & successor injectivity (`peano_succ_inj`, `Z` without `ax_reg` or `ax_pow`), `nat_zero_add_imp`, `nat_add_total`, `nat_add_succ_l`, `nat_add_comm`, `nat_add_zero_inv`, `nat_add_assoc_ex`, `nat_mul_zero`, `nat_mul_succ_eq`, `nat_mul_one_r`, `int_add_comm`, `int_add_zero_r/l`, `int_add_neg_r/l`, `int_neg_unique`, `rat_neg_invol/closed/total`, zero-coercion lifts into `ℚ`, and full 9-tier strength-ladder witnesses (`Z_Reg`: `set_no_self_mem` / `set_no_two_cycle`; `ZF`: `rep_image_exists`; `Z + [ax_ac]`: `zfc_choice_fn_exists`; `Inacc2`: `inacc2_nested_universes_exist`; `TG`: `tg_universe_above_exists`).
  - `stdlib/08_stdset_mul_rat.zet`: `nat_add_succ_inv`, `nat_add_unique`, `nat_add_assoc`, `nat_zero_mul`, `nat_mul_succ_l`, `nat_mul_comm`, `int_mul_comm`, and full cross-multiplied reduced rational addition commutativity `rat_add_comm` — all verified strictly inside `Z` (0 `ax_reg`, 0 `ax_rep`, 0 `ax_ac`).
  - `stdlib/stdset.zet`: single umbrella entrypoint verified by `zet verify stdlib/stdset.zet`.
- **Reproducible cross-system benchmark suite** (`benchmarks/run_benchmarks.py`, `benchmarks/lean4/*.lean`, `benchmarks/results.json`, `benchmarks/BENCHMARK_REPORT.md`): same-machine, same-clock Zet `v0.4.0` (cold/warm Dual-Oracle, isolated `mm0-c`, isolated `audit_mmb_axioms.py`) vs Lean 4 reference tasks (using direct toolchain binary and verbatim `#print axioms` output), plus verified specification-only comparison against pinned `vendor/mm0/examples/set.mm0` (zero fabricated timings).
- **Technical whitepaper** (`docs/WHITEPAPER.md`): formal design, `SB-STC` semantics, Dual-Oracle TCB & upstream `mm0-c @ d2ba6e7d` `ret_deps != 0` closure, LSP/cache architecture, `StdSet` exact footprint table & scope boundaries, benchmarks, and properly attributed related work.
- **Release hygiene & CI**: `LICENSE` (MIT), `.gitignore`, `.github/workflows/ci.yml` (enforcing `zet verify` as the sole zero-trust certification entrypoint), `tools/check_vsix_package.py` (offline `.vsix` manifest/archive checker), and `tests/gate4_integration.rs`.
- **Version bump**: `0.3.0` → `0.4.0` (`Cargo.toml`, `src/main.rs`, `editors/zet-vscode/package.json`).

## [0.3.0] — Gate 3 (LSP 3.17, VS Code Extension, Automation & Incremental Cache)
- Zero-dependency RFC 8259 JSON (`src/json.rs`), FIPS 180-4 SHA-256 & tamper-resistant `zet-cache-v2` incremental build cache (`src/cache.rs`, `zet build/verify --cache-dir`; `verify` always re-runs Dual-Oracle on warm hits and evicts poisoned entries).
- Proof-producing automation (`src/tactic_auto.rs`): `eq_chain`, `arith` (lazy well-founded congruence closure with `max_edge_idx`), `tauto` (bounded depth-6), and `GoalRecorder` snapshots; `stdlib/06_auto_demo.zet`.
- Zero-dependency Rust LSP 3.17 JSON-RPC 2.0 server (`src/lsp.rs`, `zet lsp`) with UTF-8 byte ↔ UTF-16 code-unit alignment, red/yellow diagnostics (`over-provisioned-budget`), `hover`, `documentSymbol`, `completion`, cross-document overlay sync (including symlinked ancestors and `didClose` refresh), `zet/goalState`, and `zet/budgetMeter`.
- Zero-`npm`-runtime-dependency VS Code extension (`editors/zet-vscode/`) with `enableScripts: false` + strict HTML escaping & CSP InfoView.
- `tests/gate3_integration.rs` (including 150-case deterministic `.mmb` binary mutation/fuzz harness and full headless LSP E2E).

## [0.2.0] — Gate 2 (`SB-STC` Soft Types, LCF Tactic Engine & `ℕ ⊆ ℤ ⊆ ℚ`)
- Strength-Budgeted Soft-Type Calculus (`src/soft_type.rs`): `soft_type`, `cluster sub/term/attr`, `instance`, `def_unique`, `@[simp]`, `induction_rule`, monotone branch-and-bound weakest-footprint selection.
- Proof-producing LCF tactic engine (`src/tactic.rs`): `by { ... }`, `calc { ... }`, `by_cluster`, `TacSnapshot` speculative rollback, and `zet clusters` CLI subcommand.
- `stdlib/01b_fol_extra.zet`, `stdlib/03_sets_and_nats.zet`, `stdlib/04_numbers_hierarchy.zet` (true-inclusion `ℕ ⊆ ℤ ⊆ ℚ` without `ax_reg`), `stdlib/05_tagged_structures_and_budget_demo.zet` (`CommSemiring` diamond, `Z` vs `ZFC` weakest-footprint demo, `Inacc1` gate).

## [0.1.0] — Gate 1 (Compiler MVP & Dual-Oracle Binary Emitter)
- Zero-dependency `std`-only Rust compiler & deterministic hash-consed MM0B v1 emitter (`zet check/build/verify/audit`), `stdlib/01_fol.zet` (80 theorems), `stdlib/02_cantor.zet` (Cantor's theorem).
- Closed upstream `digama0/mm0 @ d2ba6e7d` `mm0-c` `verifier.c` L446–462 open-`def` (`ret_deps != 0`) soundness bug via dual-layer lock in `src/env.rs` and `tools/audit_mmb_axioms.py` without modifying read-only `vendor/mm0/`.
