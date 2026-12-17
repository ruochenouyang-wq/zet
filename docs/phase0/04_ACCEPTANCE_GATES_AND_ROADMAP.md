# Zet Phase 0 — Upgraded 5-Gate Zero-Trust Acceptance Protocol & Roadmap

## 1. Governance Model (Upgraded from `zfc-ordinal-audit`)
We retain the battle-tested **three-branch separation of powers**:
- **R&D AI**: Designs and implements Zet (`Rust` compiler, MMB exporter, soft-type elaborator, tactic engine, LSP, `StdSet`).
- **Independent QA / Red-Team AI**: Operates in an isolated test workspace; attacks logical soundness, budget soundness, fuzz/mutation resistance, and CLI/LSP edge cases.
- **Independent Reviewer AI**: Zero-trust white-box code & proof review, baseline integrity verification, originality verification, and snapshot archiving at every Gate.
- **Human Lead**: Final sign-off on Phase goals, syntax ergonomics, and release milestones.

### 5 New Proof-Assistant-Specific Acceptance Mechanisms (Upgrades for `Zet`)
Because `Zet` is a **formal proof compiler targeting MM0**, every gate enforces 5 concrete mechanical checks beyond standard software QA:

1. **Gate Mechanic A · Dual-Oracle Zero-Trust Verification (Mandatory on Every Commit & Gate)**
   - **Oracle 1 (`tools/mm0-c`)**: Official read-only upstream `digama0/mm0 @ d2ba6e7d` C reference verifier MUST return `exit 0` on every compiled `M.mmb < M.mm0`.
   - **Oracle 2 (`tools/audit_mmb_axioms.py`)**: Independent standalone Python binary `.mmb` + frozen-prefix auditor MUST verify: (a) `M.mm0` begins byte-for-byte with SHA-256-locked `spec/zet_zfc.mm0` and declares **0 post-base `sort`/`term`/`axiom`/`input`/`output`**, (b) **0 `Sorry` (`0x20`) opcodes** and strict `verifier.c`-faithful MMB frames/opcodes, (c) **0 non-whitelist axioms** outside the frozen 27 axioms, and (d) 100% public theorem manifest coverage with every theorem's transitive binary axiom closure $\subseteq$ declared `budget [...]`.
2. **Gate Mechanic B · Dual Red-Team Attack Suite (`Soundness` + `Budget Smuggling`)**
   - **Logical Soundness Red-Team**: Adversarial `.zet` inputs attempting to prove `False` via variable capture, shadowed bound variables, cyclic definitions, malformed quantifiers, or invalid soft-type casts — **100% must fail in BOTH `zet` AND `mm0-c`**.
   - **Budget-Smuggling Red-Team (Unique to Zet)**: Adversarial `.zet` inputs attempting to sneak `ax_rep`, `ax_ac`, or `ax_inacc1` inside `budget [Z]` via transitive soft-type clusters, `@[simp]` lemmas, structure instances, or indirect constant definitions — **100% must be blocked at elaboration time AND caught by Oracle 2 if forced**.
3. **Gate Mechanic C · Binary Certificate Mutation & Fuzz Testing**
   - Automated mutation harness randomly flips opcodes, strips hypotheses, swaps bound-variable indices, or corrupts `UHyp`/`Thm` streams in emitted `.mmb` files — verifies `mm0-c` rejects 100% of corrupted certificates and `audit_mmb_axioms.py` catches injected axioms/sorries without crashing.
4. **Gate Mechanic D · Bit-for-Bit Deterministic Compilation**
   - Compiling any `.zet` suite twice (and across cold/warm caches) MUST produce **identical SHA-256 digests** for `.mm0`, `.mmb`, and `.budget.json` (zero `HashMap` ordering non-determinism).
5. **Gate Mechanic E · Programmatic LSP JSON-RPC E2E Suite (Phase 2+)**
   - Headless LSP client tests `initialize`, `didOpen`, `didChange`, `hover`, `diagnostics`, and `zet/goalState` directly over stdio JSON-RPC, asserting live Goal States, soft-type display, and real-time budget violations.

---

## 2. Phased Roadmap & Gate Exit Criteria

| Gate | Scope | Hard Exit Criteria (DoD) |
| :--- | :--- | :--- |
| **Gate 0 (Phase 0)** | Spec freeze + pinned `mm0-c` + independent `.mmb` auditor | `vendor/mm0` locked read-only; `tools/mm0-c` compiled; `spec/zet_zfc.mm0` accepted by `mm0-c` with minimal `.mmb`; `tools/audit_mmb_axioms.py` built and tested on positive + injected-axiom/sorry negative `.mmb` cases; Reviewer approves all 4 Phase 0 specs. |
| **Gate 1 (Phase 1 · MVP)** | Rust compiler core (`zet` CLI): lexer/parser, FOL + ZFC kernel AST, proof-term elaborator, **real `.mm0`/`.mmb` binary emitter**, static budget checker | End-to-end `.zet` compilation & Dual-Oracle PASS (`mm0-c` + `audit_mmb_axioms.py`) for **Propositional/FOL core + Set basics + Cantor's Theorem (`budget [Z]`, verified 0 `Rep`/0 `AC`)**; Soundness + Budget-Smuggling Red-Team 100% blocked; bit-for-bit deterministic `.mmb`. |
| **Gate 2 (Phase 2 · Core Innovation)** | **Strength-Budgeted Soft Type System (`SB-STC`)** + interactive Tactic engine (`intro`, `apply`, `exact`, `rw`, `simp`, `cases`, `induction`, `use`, `have`, `calc`) + tagged structures | Dual-Oracle PASS for **true-inclusion `ℕ ⊆ ℤ ⊆ ℚ` zero-coercion arithmetic** (`budget [Z]`), **weakest-footprint automatic lemma selection demo** (`Z` vs `ZFC` dual-path test), and **pluggable `Inacc1` universe gate**; Budget-Smuggling Red-Team via clusters/`simp`/structures 100% blocked. |
| **Gate 3 (Phase 3 · IDE & Scale)** | Rust LSP server + VS Code Extension (`zet-vscode`) + proof-producing arithmetic/equality conversions + incremental build cache | LSP JSON-RPC E2E suite 100% PASS (live Goal InfoView, soft-type hover, live axiom-budget meter, yellow/red squiggles); mutation/fuzz test suite 100% PASS. |
| **Gate 4 (Phase 4 · StdSet & Release)** | Curated `StdSet` showcase library + cross-system comparison benchmark (vs Lean 4 / Metamath `set.mm`) + technical paper/whitepaper + GitHub release | Full `StdSet` verified by `mm0-c` + `audit_mmb_axioms.py` in `< 2s`; reproducible benchmark tables; final 3-party sign-off. |
