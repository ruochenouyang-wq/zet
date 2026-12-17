# Zet (`zet` v0.4.0)

**A Strength-Budgeted, Soft-Typed First-Order Set-Theoretic Proof Language** implemented in zero-dependency `std`-only Rust (0 external crates, 0 `HashMap`/`HashSet`), compiled to deterministic MM0/MMB certificates and verified by a mandatory **Dual-Oracle zero-trust pipeline**.

> **Important Security Note**: `zet build` (with or without `--cache-dir`) skips Dual-Oracle verification. **`zet verify` is the sole zero-trust certification entrypoint**—even on warm cache hits, it always re-executes both `tools/mm0-c` and `tools/audit_mmb_axioms.py`.

## Why Zet?

Existing proof assistants report axiom usage *after* a proof is finished (`#print axioms`, Metamath usage inspection). Zet elevates **axiomatic strength** (`FOL ⊂ BST ⊂ Z ⊂ Z_Reg ⊂ ZF ⊂ ZFC ⊂ Inacc1 ⊂ Inacc2 ⊂ TG`) into a first-class elaboration discipline over a frozen 27-axiom independent-basis MM0 specification ([spec/zet_zfc.mm0](spec/zet_zfc.mm0), `133` lines):

- **Zero post-base TCB extensions**: Emits only conservative `def` and proven `theorem` declarations appended to the byte-for-byte frozen `spec/zet_zfc.mm0` prefix (locked by [spec/zet_zfc.sha256](spec/zet_zfc.sha256)).
- **Mandatory Dual-Oracle Verification (`zet verify`)**:
  1. **Oracle 1 (Logical Soundness)**: official pinned read-only upstream [`digama0/mm0 @ d2ba6e7d`](vendor/LOCKFILE.txt) (`tools/mm0-c`, `100,456` B binary / `2,857` C lines).
  2. **Oracle 2 (Prefix, `ret_deps == 0`, & Binary Budget Soundness)**: standalone zero-dependency [tools/audit_mmb_axioms.py](tools/audit_mmb_axioms.py) (`705` lines, running on Python 3), auditing raw `.mmb` bytecode against `spec/zet_zfc.mm0`, `spec/zet_zfc.sha256`, the 100%-coverage `.budget.json` manifest (including exact `FOL without [...]` exclusions), and enforcing `ret_deps == 0` across all `num_terms` (plus `nargs < 65535`). Together with `src/env.rs`, this closes an upstream `mm0-c @ d2ba6e7d` soundness bug (`verifier.c` L446–462) where open `def`s with escaping bound parameters bypassed disjoint-variable checks—without modifying read-only `vendor/mm0/`.
- **Monotonic anti-smuggling & weakest-footprint elaboration**: Nested `budget [...]` blocks may only tighten monotonically; dead `let` bindings remain budget-checked; `SB-STC` clusters and `@[simp]` filter strictly on `axioms ⊆ active_budget` and choose weakest-footprint derivations deterministically via monotone branch-and-bound.
- **Bit-for-bit deterministic builds**: Identical `.mm0` / `.mmb` / `.budget.json` across repeated cold and warm runs.

## Quick Start

```bash
# After cloning, fetch the pinned vendor/mm0 submodule and compile Oracle 1 once:
git submodule update --init --recursive
cc -O2 -Wall -o tools/mm0-c vendor/mm0/mm0-c/main.c

cargo build --release

# Sole zero-trust certification entrypoint (runs BOTH mm0-c and audit_mmb_axioms.py)
./target/release/zet verify stdlib/stdset.zet --cache-dir .zet-cache

# Inspect per-theorem minimal tier and exact set-axiom footprint
./target/release/zet audit    stdlib/02_cantor.zet
./target/release/zet clusters stdlib/05_tagged_structures_and_budget_demo.zet
```

### CLI Subcommands

| Command | Description |
|---|---|
| `zet check <file.zet> [--root <dir>]` | Parse, elaborate, and statically enforce axiom budgets. |
| `zet build <file.zet> --out-dir <dir> [--cache-dir <dir>] [--root <dir>]` | Emit deterministic `<stem>.mm0`, `<stem>.mmb`, and `<stem>.budget.json` (optional SHA-256-verified cache; **does not run Dual-Oracle**). |
| `zet verify <file.zet> [--out-dir <dir>] [--cache-dir <dir>] [--root <dir>]` | **Sole zero-trust entrypoint**: build/restore and run **both** Oracle 1 (`mm0-c`) and Oracle 2 (`audit_mmb_axioms.py`), including on warm cache hits (evicts poisoned entries on oracle failure). |
| `zet audit <file.zet> [--root <dir>]` | Print per-theorem minimal tier, declared bound, and exact set-axiom footprint. |
| `zet clusters <file.zet> [--root <dir>]` | Print registered `SB-STC` soft types, clusters, instances, `@[simp]`, and `def_unique` rules. |
| `zet lsp [--root <dir>]` | Start the zero-dependency LSP 3.17 JSON-RPC 2.0 server over stdin/stdout (`zet/goalState`, `zet/budgetMeter`). |

## Curated `StdSet` Library (`183` defs, `405` theorems, `0` `sorry`)

| Module | Contents & Verified Minimal Tiers |
|---|---|
| [stdlib/01_fol.zet](stdlib/01_fol.zet) | 80 classical FOL theorems — strictly `FOL` *(Gate 1 frozen)*. |
| [stdlib/02_cantor.zet](stdlib/02_cantor.zet) | Cantor's theorem (`cantor_diagonal` = `FOL + ax_sep`; `cantor_powerset` = `FOL + ax_sep + ax_pow ⊂ BST`) *(Gate 1 frozen)*. |
| [stdlib/01b_fol_extra.zet](stdlib/01b_fol_extra.zet) | 38 additional pure-`FOL` tactic & congruence helpers *(Gate 2 frozen)*. |
| [stdlib/03_sets_and_nats.zet](stdlib/03_sets_and_nats.zet) | Set constructors, `def_unique` (`is_empty_set`, `is_omega_set`), `ω`, `nat_ind_set`, `nat_zero_or_succ`, `nat_transitive`, `nat_elem_is_nat` (`⊆ Z`) *(Gate 2 frozen)*. |
| [stdlib/04_numbers_hierarchy.zet](stdlib/04_numbers_hierarchy.zet) | True-inclusion `ℕ ⊆ ℤ ⊆ ℚ` definitions with disjointness proved **without `ax_reg`**, `nat_add_zero`/`succ`/`zero_add`, `int_neg_invol`/`total`, `is_rat_add`, zero-coercion `by { soft_type }` (`⊆ Z`) *(Gate 2 frozen)*. |
| [stdlib/05_tagged_structures_and_budget_demo.zet](stdlib/05_tagged_structures_and_budget_demo.zet) | Tagged-map `CommSemiring` diamond, `Z` vs `ZFC` weakest-footprint dual-path demo, and pluggable `Inacc1` Grothendieck universe gate *(Gate 2 frozen)*. |
| [stdlib/06_auto_demo.zet](stdlib/06_auto_demo.zet) | Proof-producing automation (`eq_chain`, `arith`, `tauto`), including `auto_arith_fol_no_bloat <= [FOL]` and `1 + 2 = 3` *(Gate 3 frozen)*. |
| [stdlib/07_stdset_algebra.zet](stdlib/07_stdset_algebra.zet) | `opair_snd_eq` (`FOL`), Boolean set algebra (`BST`), Russell's no-universal-set (`ax_sep`), `peano_succ_inj`, `nat_add_total`/`succ_l`/`comm`/`zero_inv`/`assoc_ex`, `nat_mul_zero`/`succ`/`one_r`, `int_add_comm`/`zero_r`/`zero_l`/`neg_r`/`neg_l`, `int_neg_unique`, `rat_neg_invol`/`closed`/`total`, zero-coercion lifts into `ℚ`, and all remaining 9-tier witnesses (`Z_Reg`, `ZF`, `Z + [ax_ac]`, `Inacc2`, `TG`). |
| [stdlib/08_stdset_mul_rat.zet](stdlib/08_stdset_mul_rat.zet) | `nat_add_succ_inv`, `nat_add_unique`, `nat_add_assoc`, `nat_zero_mul`, `nat_mul_succ_l`, `nat_mul_comm`, `int_mul_comm`, and full cross-multiplied reduced rational addition commutativity `rat_add_comm` — all `⊆ Z` (0 Reg / 0 Rep / 0 AC). |
| [stdlib/stdset.zet](stdlib/stdset.zet) | Single umbrella importing the full `StdSet` (`183` defs, `405` theorems). |

See [docs/WHITEPAPER.md](docs/WHITEPAPER.md) Section 7.2 for the exact list of proved vs. explicitly deferred `ℤ`/`ℚ` laws (e.g., `gcd`-based `rat_add` totality/associativity, `int_add` associativity, distributivity, and `ℝ` are deferred to future work).

## Benchmarks (Apple M5 Pro, macOS 27.2.1, median of 5 runs)

Reproduce via `python3 benchmarks/run_benchmarks.py --runs 5 --warmup 1` (see [benchmarks/BENCHMARK_REPORT.md](benchmarks/BENCHMARK_REPORT.md) and [benchmarks/results.json](benchmarks/results.json) for full Lean 4.36.0 reference runs, `#print axioms` output, caveats, and pinned `vendor/mm0/examples/set.mm0` spec-only comparison):

| Module | Defs | Thms | `.mmb` (B) | Cold `zet verify` | Warm `zet verify` | `mm0-c` | `audit_mmb_axioms.py` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `02_cantor` | 8 | 88 | 14,787 | 45.65 ms | 43.31 ms | 2.58 ms | 27.59 ms |
| `06_auto_demo` | 93 | 267 | 146,785 | 130.20 ms | 56.09 ms | 2.86 ms | 37.39 ms |
| `stdset` | 183 | 405 | 763,349 | 1,340.21 ms | 100.68 ms | 4.36 ms | 76.93 ms |

*(Metamath CLI and `set.mm` are not installed on the benchmark host; no Metamath timings are reported.)*

## IDE Support (`zet lsp` & `editors/zet-vscode/`)

- **Rust LSP 3.17 server (`src/lsp.rs`)**: strict `Content-Length` framing (`16 MiB` cap), UTF-8 byte ↔ UTF-16 code-unit conversion, red error & yellow `over-provisioned-budget` diagnostics, hover, document symbols, completion, cross-file overlay refresh (including symlinked ancestors and `didClose`), `zet/goalState`, and `zet/budgetMeter`.
- **VS Code extension ([editors/zet-vscode/](editors/zet-vscode/))**: zero `npm` runtime dependencies, `--` line comments (matching `src/lexer.rs` 1:1), live InfoView Webview (`enableScripts: false`, strict CSP & HTML escaping), and offline `.vsix` manifest/archive checker ([tools/check_vsix_package.py](tools/check_vsix_package.py)). *Note*: verified via static audit, `node --check`, mocked Node.js security/framing harnesses, and `.vsix` archive validation; a live VS Code desktop GUI smoke test has not yet been recorded.

## Testing & CI

```bash
cargo test
python3 tools/phase0_verify_spec.py
node --check editors/zet-vscode/extension.js
python3 tools/check_vsix_package.py
```

The GitHub Actions workflow ([.github/workflows/ci.yml](.github/workflows/ci.yml)) rebuilds `tools/mm0-c` from pinned `vendor/mm0`, verifies frozen TCB hashes and zero `HashMap`/`HashSet` in `src/`, runs all Rust & Python tests with `-D warnings`, and executes `zet verify stdlib/stdset.zet` (cold and warm) as the sole certification entrypoint.

## Documentation & License

- [docs/WHITEPAPER.md](docs/WHITEPAPER.md) — technical whitepaper (design, `SB-STC`, `mm0-c` `ret_deps != 0` closure, `StdSet`, benchmarks, related work).
- [benchmarks/BENCHMARK_REPORT.md](benchmarks/BENCHMARK_REPORT.md) — reproducible cross-system benchmark report.
- [docs/phase0/](docs/phase0/) — frozen Phase 0 architecture, originality charter, MM0 spec contract, `SB-STC` spec, and 5-Gate roadmap.
- [CHANGELOG.md](CHANGELOG.md) — release history (`v0.1.0`–`v0.4.0`).
- [LICENSE](LICENSE) — MIT.
