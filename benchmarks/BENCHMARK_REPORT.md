# Zet Cross-System Benchmark Report

Generated reproducibly via `python3 benchmarks/run_benchmarks.py` (no fabricated numbers).

## 1. Host Environment & Methodology

- **OS / Arch**: `macOS-27.2.1-arm64-arm-64bit-Mach-O` (`arm64`)
- **CPU**: `Apple M5 Pro`
- **RAM**: `24 GiB`
- **Zet**: `zet 0.4.0 — Strength-Budgeted First-Order Set-Theoretic Proof Language` (`--release`, `cargo 1.100.1 (3acc79c0c 2026-11-05)`)
- **C compiler**: `Apple clang version 21.0.0 (clang-2100.4.1.1)`
- **Python (Oracle 2 runtime)**: `3.15.2`
- **Lean 4**: `Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Metamath**: not installed locally (no timings reported; spec-only comparison against pinned `vendor/mm0/examples/set.mm0`)
- **Protocol**: `1` warmup run(s) + `5` measured run(s) per target using `time.perf_counter()`.

### Methodological Caveats
1. **Zet vs Lean 4 are not identical proof-obligation sizes or logics**: Zet targets classical first-order set theory (27 axioms, compiled to standalone `.mmb` bytecode verified by two external subprocesses), whereas Lean 4 checks dependent type theory (CIC) in-process against precompiled `.olean` core libraries.
2. **Zet `warm verify` still runs BOTH oracles**: `zet verify --cache-dir` skips Rust parsing/elaboration on cache hit, verifies sidecar SHA-256s, and **still** executes both `tools/mm0-c` and `tools/audit_mmb_axioms.py`.
3. **Binary size is not kernel-only LOC**: `libleanshared.dylib` bundles Lean 4's full compiler, elaborator, tactic framework, LSP, and runtime, whereas `tools/mm0-c` is strictly a standalone `.mm0`/`.mmb` verifier (and Oracle 2 runs on the host Python 3 interpreter).

## 2. Trusted Computing Base (TCB) Measurements

| Component | Size | Notes |
|---|---:|---|
| `spec/zet_zfc.mm0` | 133 lines (6,896 B) | Frozen 27-axiom basis (`7dae7fd59195...`) |
| `tools/mm0-c` (Oracle 1) | 2,857 C lines (100,456 B bin) | Read-only upstream `digama0/mm0 @ d2ba6e7d` |
| `tools/audit_mmb_axioms.py` (Oracle 2) | 705 Py lines (30,253 B) | Standalone auditor (`a7fb984e9854...`), runs on Python 3 |
| Lean 4 `libleanshared` (full toolchain lib) | 174.7 MiB (183,162,704 B) | Full compiler + elaborator + kernel + LSP (not kernel-only) |

## 3. Zet `v0.4.0` Verification Timings (median ms)

| Module | Defs | Thms | `.mmb` (B) | Cold `zet verify` | Warm `zet verify` | Oracle 1 (`mm0-c`) | Oracle 2 (`audit`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `01_fol` | 0 | 80 | 11,554 | 44.71 ms | 42.84 ms | 2.32 ms | 27.24 ms |
| `02_cantor` | 8 | 88 | 14,787 | 45.65 ms | 43.31 ms | 2.58 ms | 27.59 ms |
| `05_tagged_structures_and_budget_demo` | 115 | 276 | 148,471 | 131.65 ms | 56.36 ms | 2.88 ms | 37.85 ms |
| `06_auto_demo` | 93 | 267 | 146,785 | 130.20 ms | 56.09 ms | 2.86 ms | 37.39 ms |
| `stdset` | 183 | 405 | 763,349 | 1340.21 ms | 100.68 ms | 4.36 ms | 76.93 ms |

### Artifact SHA-256 Digests

| Module | `.budget.json` | `.mm0` | `.mmb` |
|---|---|---|---|
| `01_fol` | `da70ef2e2323b9c22503124461de2940daf707b6bdbd698a2baf6739f52b3d17` | `06a6dcc996e2cb525f0b413a0025ca4a334f409cb072a5d10397ab8cc4d5b18a` | `8cea018f67fac067164622ecd77b37ba0a3b7d46af0d77e3339f8b6032edff25` |
| `02_cantor` | `66a4ea4b9aeaeaf6e33bb55d14ffc06efc78b09adde6c13d2dfa847b9eec1de4` | `e6f60345ff7992031b5ee2af2be9557f39810ebc0473ac717694ba506c798159` | `ace7dd5c35efeb23bfb1506c2108a8acae1c2f1dd70330e2ca7a4ce0398b01c0` |
| `05_tagged_structures_and_budget_demo` | `afcace3c94b1e35d0dd2a9d6e3f10253a67b00a49b164113b05de4a840895211` | `b8775d35db0273624788ab64d9a2df68dfdb2bf8579831e0f1df349b991572a5` | `749cf0ab35acb5744231001e11dfd6e861b1c58a263ef419fd5a4a3d90abbe16` |
| `06_auto_demo` | `7ef4ed4fe0dfba7ca1bb9fdf6fe4bd22909159241a5834621d2e9b9aeeb53963` | `0326d7217752b9914af8170a90192c62ce6c78c8e8211563c4d6f18c05558c1a` | `cc27a4d3b3a0c6be6951402c3a1e1e3013f6b5783329951e96afb841e323a8e6` |
| `stdset` | `cd88ee20fa9d7fc097ee57b426448be1378fbbb1c1d692eddedd293eb3bbeaca` | `c54a69b183c572e728f1aa279beff2a2e516dcdadc26cb5de3fe84ee784f7925` | `2ffab46022d131d59aab79b3c148c3792317f08eb0e658466f892ecf7f440423` |

## 4. Lean 4 Same-Machine Reference Tasks (median ms, cold `lean <file>`)

| File | Lines | Median (ms) | Min / Max (ms) |
|---|---:|---:|---:|
| `bench_cantor.lean` | 29 | 146.00 ms | 145.53 / 146.87 ms |
| `bench_numbers.lean` | 19 | 147.58 ms | 147.45 / 148.92 ms |
| `bench_sets_peano.lean` | 14 | 144.12 ms | 144.00 / 146.18 ms |

### Observed `#print axioms` Output

```text
--- bench_cantor.lean ---
'cantor_classical' depends on axioms: [propext, Classical.choice, Quot.sound]
'cantor_no_choice' does not depend on any axioms
'russell_pred' does not depend on any axioms
--- bench_numbers.lean ---
'nat_add_comm_b' does not depend on any axioms
'int_add_comm_b' depends on axioms: [propext]
'int_mul_comm_b' depends on axioms: [propext]
--- bench_sets_peano.lean ---
'peano_succ_inj_b' does not depend on any axioms
'classical_em_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'choice_witness' depends on axioms: [Classical.choice]
```

## 5. Axiom-Basis Comparison (Zet `spec/zet_zfc.mm0` vs Pinned `vendor/mm0/examples/set.mm0`)

> **Note**: `metamath` CLI and `set.mm` are not installed on this host, so **no Metamath timing numbers** are claimed. The comparison below inspects only the pinned read-only `vendor/mm0/examples/set.mm0` file in this repository.

| Property | `spec/zet_zfc.mm0` (Zet) | `vendor/mm0/examples/set.mm0` |
|---|---|---|
| Size | 133 lines (6,896 B) | 100 lines (4,111 B) |
| Primitive axioms | 27 (14 FOL + 13 Set/LC) | 24 |
| Primitive `ax_emp`, `ax_pair`, `ax_sep` | Yes (separates `BST` and `Z` from `ZF`) | No (derived from `ax_rep` / `ax_pow` / `ax_un`) |
| `ax_ac` encoding | Kuratowski ordered-pair choice function (`wopair`) | Unordered witness `E. w (w es. x /\ y es. w /\ z es. w)` |
| Large-cardinal ladder (`Inacc1`, `Inacc2`, `TG`) | Opt-in (`ax_inacc1`, `ax_inacc2`, `ax_tg`) | Not declared |
| Extra `sort class` (`ax_8b`, `ax_clab`) | No (pure 1-sorted `set` + `wff`) | Yes |
