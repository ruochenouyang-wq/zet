# Zet Phase 0 — Architecture, Originality & Non-Collision Charter

## 1. Mission Statement
**Zet** (`.zet`) is a **strength-budgeted, soft-typed first-order set-theoretic proof language** implemented in Rust that compiles every proof to a standard **MM0 specification + `.mmb` binary certificate** independently verified by the official upstream **`mm0-c`** C reference verifier (`digama0/mm0 @ d2ba6e7d`).

> **Core Thesis**: Existing proof assistants treat foundational axiom strength as a *post-hoc diagnostic* (`#print axioms`, Metamath `$j avoids`). **Zet** elevates **Axiom-Strength Budgets** (`FOL ⊂ BST ⊂ Z ⊂ Z+Reg ⊂ ZF ⊂ ZFC ⊂ Inacc(1) ⊂ Inacc(2) ⊂ TG`) into a **first-class elaboration effect system** governing soft-type cluster inference, algebraic structure resolution, and tactic search (`simp` / `rw` / `auto`) *at proof-elaboration time*—while delegating ultimate logical soundness to the zero-trust MM0 kernel.

---

## 2. Explicit Originality & Non-Collision Boundaries

To maintain strict scientific honesty and zero wheel-reinvention:

| Component | Prior Art & Proper Attribution | Zet's Explicit Posture |
| :--- | :--- | :--- |
| Zero-trust minimal FOL/MMB verification kernel | Mario Carneiro's **MM0 / `mm0-c`** (`digama0/mm0`) | **Reused directly as read-only zero-trust backend** (never claimed as original) |
| Modern first-order ZFC proof assistant + Scala tactics | **LISA** (Guilloud, Gambhir & Kunčak, ITP 2023; Guilloud, Gilot & Kunčak, ITP 2024; EPFL) | Explicitly distinguished; Zet does not compete as a generic Scala-embedded ZFC prover |
| Soft types & attribute clusters on set theory | **Mizar** (Trybulec 1973), **Isabelle/Mizar** (Kaliszyk, Pąk & Urban), **Isabelle/Set & Soft Types** (Krauss 2010; Chen, Kappelmann & Krauss) | Foundational inspiration; extended in Zet with **strength-indexed clusters** |
| Extensible keyed-map algebraic structures in ZFC | **Metamath `set.mm`** extensible structures | Reused as proven encoding pattern; extended with **budget-filtered resolution** |
| **Strength-Budgeted Soft-Type & Tactic Elaboration + Independent `.mmb` Axiom-Footprint Verification** | **Novel contribution of Zet** | Core original contribution: prevents foundational inflation *during* elaboration and proves zero axiom smuggling directly from binary `.mmb` proof bytes |

---

## 3. Layered System Architecture (Strict LCF Trust Isolation)

```
┌─────────────────────────────────────────────────────────────────────────┐
│ Layer 4 · StdSet Library & Cross-System Benchmarks                      │
│   FOL / Sets / Cantor / True-Inclusion ℕ ⊆ ℤ ⊆ ℚ / Budgeted Algebra     │
├─────────────────────────────────────────────────────────────────────────┤
│ Layer 3 · Developer Experience (Rust CLI + LSP + VS Code Extension)     │
│   Live Goal InfoView · Soft-Type Hover · Live Axiom-Budget Meter        │
├─────────────────────────────────────────────────────────────────────────┤
│ Layer 2 · Budget-Aware Tactic & Proof-Producing Computation Engine      │
│   intro / apply / exact / rw / simp / cases / induction / calc / conv   │
├─────────────────────────────────────────────────────────────────────────┤
│ Layer 1 · Strength-Budgeted Soft-Type & Structure Elaborator            │
│   Types-as-Predicates · Budget-Indexed Clusters · Tagged Structures     │
├─────────────────────────────────────────────────────────────────────────┤
│ Layer 0 · Zero-Trust Dual-Oracle Verification Backend                   │
│   (1) Official read-only `mm0-c` (Logical Soundness of .mm0 + .mmb)     │
│   (2) Independent `audit_mmb_axioms.py` (Binary Budget Soundness)       │
└─────────────────────────────────────────────────────────────────────────┘
```

### Trust Boundary Invariant
**Trusted Computing Base (TCB)** = ONLY:
1. `spec/zet_zfc.mm0` (133 lines, SHA-256 frozen in `spec/zet_zfc.sha256`, 27 human-auditable FOL + ZFC/Inacc/TG axioms),
2. Official read-only `vendor/mm0/mm0-c` (~98 KB compiled C verifier), and
3. `tools/audit_mmb_axioms.py` (standalone zero-dependency binary `.mmb` + frozen-prefix auditor).

The entire Rust compiler (`zet` parser, soft-type elaborator, cluster solver, tactic engine, LSP) is **completely outside the TCB**.
