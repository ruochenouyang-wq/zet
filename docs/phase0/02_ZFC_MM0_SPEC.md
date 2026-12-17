# Zet Phase 0 — ZFC-to-MM0 Formal Specification & Binary Certificate Contract

## 1. Why an Independent Axiom Basis?
In Metamath's `set.mm` and `vendor/mm0/examples/set.mm0`, Empty Set, Pairing, and Separation are derived from Replacement (`ax_rep`). While parsimonious for pure ZFC, that design makes **Zermelo set theory `Z`** (`ZFC - Rep - AC`) unobservable because every use of `∅`, `{a, b}`, or `{x ∈ a | φ}` becomes tainted by `ax_rep`.

`spec/zet_zfc.mm0` therefore declares an **independent canonical axiom basis** with **27 axioms (14 FOL + 13 Set)** cleanly partitioned into a **strictly monotonic strength lattice**:

| Budget Atom / Profile | Primitive MM0 Axioms Included | Proof-Theoretic Calibration |
| :--- | :--- | :--- |
| `FOL` | `ax_1`, `ax_2`, `ax_3`, `ax_mp`, `ax_gen`, `ax_4`–`ax_12` (14 axioms) | Pure first-order logic with `=s`, `es.` |
| `BST` | `FOL` + `ax_ext`, `ax_emp`, `ax_pair`, `ax_un`, `ax_pow`, `ax_sep` (20 axioms) | Basic / Finite Set Theory (no Infinity) |
| `Z` | `BST` + `ax_inf` (21 axioms) | Zermelo Set Theory (Tier 0 weak; **no Reg, no Rep, no AC**) |
| `Z_Reg` | `Z` + `ax_reg` (22 axioms) | Zermelo + Foundation |
| `ZF` | `Z_Reg` + `ax_rep` (23 axioms) | Zermelo–Fraenkel (Tier 0; **no AC**) |
| `ZFC` *(default)* | `ZF` + `ax_ac` (24 axioms) | Standard ZFC (Tier 0; 0 inaccessibles) |
| `Inacc1` | `ZFC` + `ax_inacc1` (25 axioms) | Tier 1 ($\text{ZFC} + 1$ strongly inaccessible cardinal) |
| `Inacc2` | `Inacc1` + `ax_inacc2` (26 axioms) | Tier 2 ($\text{ZFC} + 2$ strongly inaccessible cardinals) |
| `TG` | `Inacc2` + `ax_tg` (27 axioms) | Tier TG (Tarski–Grothendieck; monotonic superset of `Inacc2`) |

### Orthogonal Subtraction (`without [...]`)
Budgets in Zet are **exact bitmasks over the 13 non-FOL set-theoretic axioms**:
```
AxiomBit = { Ext, Emp, Pair, Un, Pow, Sep, Inf, Reg, Rep, AC, Inacc1, Inacc2, TG }
```
This supports BOTH named profiles (`budget [Z]`, `budget [ZF]`, `budget [ZFC + Inacc1]`) AND fine-grained exclusions (`budget [ZFC without AC]`, `budget [Z + AC without Reg]`, `budget [BST]`).

---

## 2. Key Soundness Properties of `spec/zet_zfc.mm0`
1. **Separation (`ax_sep`) Variable Disjointness**:
   `axiom ax_sep {x y: set} (a: set) (ph: wff y): $ E. x A. y (y es. x <-> (y es. a /\ ph)) $;`
   MM0's dependency binder guarantees `x ∉ FV(a)` and `x ∉ FV(ph)`, statically blocking Russell's paradox in the kernel.
2. **Replacement (`ax_rep`) Variable Disjointness**:
   `axiom ax_rep {x y z: set} (a: set) (ph: wff y z): ...`
   `x ∉ FV(a) ∪ FV(ph)` is enforced by MM0's binder bitset.
3. **Foundation-Independent Axiom of Choice (`ax_ac`)**:
   Unlike unordered-pair choice encodings that implicitly require `ax_reg` to rule out 2-cycles (`y₁ ∈ y₂ ∈ y₁`), `zet_zfc.mm0` formulates `ax_ac` using **Kuratowski ordered pairs** (`wopair y z p`), ensuring `Z + AC` (without `ax_reg`) is sound and directly yields choice functions.
4. **Grothendieck Universe Predicate (`wgroth u`)**:
   Defined purely conservatively in FOL via `def wgroth` (transitivity, pairing, powerset, Bourbaki U4 indexed union / replacement inside `u`, plus existence of an inductive set `w ∈ u`). In ZFC, `wgroth u` characterizes $V_\kappa$ for uncountable strongly inaccessible $\kappa$.

---

## 3. Binary `.mmb` Export & Independent Audit Contract
When `zet` compiles any `.zet` module `M.zet`:
1. `zet` emits `M.mm0` (extending `spec/zet_zfc.mm0` strictly with **conservative `def`s and proven `theorem`s** — **NEVER** emitting new `axiom` declarations outside `spec/zet_zfc.mm0`!) and companion binary proof file `M.mmb`.
2. **Oracle 1 (Logical Soundness)**: `tools/mm0-c M.mmb < M.mm0` MUST exit `0`.
3. **Oracle 2 (Budget Soundness)**: `tools/audit_mmb_axioms.py M.mm0 M.mmb --manifest M.budget.json` verifies the frozen base prefix (`spec/zet_zfc.mm0` SHA-256 lock) and parses the raw `.mmb` binary proof stream independently, verifying:
   - **Exact frozen base prefix**: `M.mm0` MUST begin byte-for-byte with frozen `spec/zet_zfc.mm0`, and introduce **zero new `sort`, primitive `term`, `axiom`, `input`, or `output`** declarations after the base;
   - **Zero `Sorry` (`0x20`) opcodes** and strict opcode/frame validity across the entire `.mmb` stream (matching `mm0-c/verifier.c`);
   - **Exact 27-axiom whitelist**: no `Axiom` (`0x02`) statements exist in `M.mmb` other than the frozen 27 axioms of `spec/zet_zfc.mm0`;
   - **100% public theorem manifest coverage & per-theorem budget soundness**: every public theorem in `M.mmb` MUST appear in `M.budget.json` (unless `--allow-partial-manifest` is explicitly passed), and its transitive closure of `Axiom` IDs reached via `Thm` (`0x14`) / `ThmSave` (`0x15`) instructions in `M.mmb` MUST be a subset of its declared budget `B`.
4. **Bit-for-Bit Determinism**: Repeated compilations of identical `.zet` inputs MUST produce identical SHA-256 hashes for both `M.mm0` and `M.mmb`.
