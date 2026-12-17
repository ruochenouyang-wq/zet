# Zet Phase 0 — Strength-Budgeted Soft-Type Calculus (`SB-STC`)

## 1. Core Idea: Soft Types Indexed by Axiom Strength
In Zet, every mathematical object is a set (`sort set` in MM0). Soft types are unary (or parametric) first-order predicates over `set`:
- `x : Nat` elaborates to the FOL formula `is_nat(x)` (equivalently `x ∈ ℕ`).
- `f : Map(A, B)` elaborates to `is_func(f, A, B)`.
- `G : Group` elaborates to `is_group(G)`.

What makes Zet's soft type system **strictly novel** compared to Mizar / Isabelle-SoftType is that **every soft-type rule carries an exact MM0-verified axiom bitmask `β ⊆ AxiomBit`**:

```text
-- 1. Subtype Cluster (free inclusion, zero coercion)
cluster sub Nat <: Int  by nat_sub_int   -- verified footprint β = {Ext, Emp, Pair, Un, Sep, Pow, Inf} = Z

-- 2. Term-Closure Cluster (operation preserves soft type)
cluster term (a : Nat) (b : Nat) |- (a + b) : Nat  by nat_add_closed   -- verified β = Z

-- 3. Conditional / Choice-Dependent Cluster (explicitly tagged with higher budget!)
cluster attr (G : Ring) |- has_max_ideal(G)  by krull_max_ideal        -- verified β = ZFC (contains AC!)
```

---

## 2. Formal Judgment & Budget-Filtering Semantics
Every elaboration context carries a **current axiom budget** `B : Budget` (a bitmask of allowed set-theoretic axioms) and a local soft-type environment `Γ = { x₁ : τ₁, ..., xₖ : τₖ }`.

The soft-type inference judgment is:
$$\Gamma \vdash_{B} t : \tau \;\rightsquigarrow\; \pi$$
meaning: *"Under local soft-type assumptions $\Gamma$ and **strictly within axiom budget $B$**, term $t$ has soft type $\tau$, witnessed by an explicit kernel proof term $\pi$ whose MM0 axiom footprint satisfies $\mathrm{Ax}(\pi) \subseteq B$."*

### Key Elaboration Rules
1. **Local Assumption**: If $(x : \tau) \in \Gamma$, then $\Gamma \vdash_B x : \tau \rightsquigarrow \mathrm{hyp}(x : \tau)$ (cost: `FOL`).
2. **Budget-Filtered Subtype Transitivity**:
   If $\Gamma \vdash_B t : \tau_1 \rightsquigarrow \pi_1$, and there is a registered cluster $c : (\tau_1 \sqsubseteq \tau_2) \text{ with } \mathrm{Ax}(c) \subseteq B$, then:
   $$\Gamma \vdash_B t : \tau_2 \rightsquigarrow \mathrm{apply}(c, \pi_1)$$
   **Crucial**: Clusters with $\mathrm{Ax}(c) \not\subseteq B$ are **invisible** during elaboration inside `budget [B]`!
3. **Budget-Filtered Term Closure**:
   If $\Gamma \vdash_B t_i : \tau_i \rightsquigarrow \pi_i$ and cluster $c : (\forall \vec{x}:\vec{\tau}.\; f(\vec{x}) : \sigma)$ has $\mathrm{Ax}(c) \subseteq B$, then:
   $$\Gamma \vdash_B f(\vec{t}) : \sigma \rightsquigarrow \mathrm{apply}(c, \vec{\pi})$$
4. **Weakest-Footprint Priority (Automatic Strength Minimization)**:
   When multiple valid clusters or `simp` rewrite lemmas match within budget $B$, the elaborator **deterministically ranks candidates by ascending axiom strength**:
   $$\text{FOL} < \text{BST} < \text{Z} < \text{Z\_Reg} < \text{ZF} < \text{ZFC} < \text{Inacc1} < \text{Inacc2} < \text{TG}$$
   (breaking ties by smaller bitcount `popcount(β)`, then lexicographical lemma name). Thus, when both a `Z` proof and a `ZFC` proof exist, Zet automatically chooses the weaker-axiom proof even inside a default `ZFC` block!

---

## 3. Decidability & Termination Guarantee (Anti-Blowup Boundary)
To prevent undecidable type checking (a well-known hazard of predicate subtyping):
1. **Cluster Graph Normalization**: Subtype clusters form a finite directed graph over soft-type head symbols. Forward closure (`τ₁ <: τ₂`) uses bounded BFS with visited-set cycle elimination — **guaranteed $O(|V| + |E|)$ polynomial time**.
2. **Structural Term-Cluster Inference**: Bottom-up single-pass over term AST depth $d$, firing only registered term-closure clusters matching the head operator and inferred argument soft-types — **guaranteed $O(d \cdot |C|)$ deterministic termination**.
3. **Explicit Side-Condition Boundary**: Arbitrary first-order side conditions (e.g., proving `y ≠ 0` for `x / y : Rat`, or `n > 0`) are **NOT** solved by unbounded search inside type inference; instead, they spawn explicit **proof obligations** dispatched first to a bounded budget-filtered `simp` pass, and if unresolved, surfaced directly to the user as clean interactive goals in VS Code InfoView!

---

## 4. Anti-Budget-Smuggling Invariants (Security Model)
A theorem or definition MUST NEVER silently exceed its declared budget `B` through indirect channels:

1. **Definition Footprint Inheritance (Conservative Relational Encoding — Zero Post-Base Axioms)**:
   - Because MM0 enforces that no post-base `axiom` may ever be emitted, Zet NEVER introduces new primitive function constants via post-base axioms.
   - Instead, pure syntactic abbreviations compile to MM0 `def`s (cost: `0` axioms), while **uniquely characterized set constructions** (`def_unique c : P(c) by existence_uniqueness_proof`) compile conservatively to a defining predicate `def is_c(x: set): wff = P(x)` paired with a proven theorem `thm_c_eu : ∃! x. is_c(x)` whose MM0 proof carries exact axiom footprint `β_def`!
   - Any theorem eliminating `c` (using its defining property) MUST invoke `thm_c_eu` in the `.mmb` proof stream, automatically inheriting `β_def` in BOTH Zet's elaborator AND Oracle 2's binary `.mmb` axiom closure with **zero TCB expansion**!
2. **Cluster & `simp` Budget Quarantine**:
   - Every cluster rule, structure instance, and `@[simp]` lemma stores its verified `.mmb` axiom bitmask `β`.
   - Inside `budget [B]`, the cluster resolver, structure resolver, and `simp` engine filter strictly on `(β & !B) == 0`.
3. **Zero-Trust Binary Backstop**:
   - Even if a future bug in Zet's Rust elaborator mistakenly fired an over-budget lemma, **Oracle 2 (`tools/audit_mmb_axioms.py`)** audits the emitted `.mmb` bytecode directly and **hard-fails** the build if any theorem's transitive `.mmb` axiom set exceeds `B`.

---

## 5. Tagged-Map Algebraic Structures (Budgeted Extensible Structures)
Following `set.mm`'s proven extensible-structure design (with explicit attribution):
- Structures are encoded as finite maps from fixed natural-number field tags (`TAG_CARRIER = 0`, `TAG_ADD = 1`, `TAG_MUL = 2`, `TAG_ZERO = 3`, ...) to component sets.
- Because `Ring` and `AddGroup` both read `TAG_CARRIER` and `TAG_ADD` at identical keys, multiple inheritance (`CommRing` inheriting from both `AddCommGroup` and `Monoid`) exhibits **zero diamond conflict**.
- Structure lookup (`a + b` → resolve `HasAdd` instance for `a, b`'s inferred soft type) obeys the exact same `(β & !B) == 0` budget filter and weakest-footprint priority!
