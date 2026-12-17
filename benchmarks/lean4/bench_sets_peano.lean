-- Self-contained Lean 4 Peano + classical choice observability benchmark (no external Mathlib).

theorem peano_zero_ne_succ (n : Nat) : Nat.succ n ≠ 0 := Nat.succ_ne_zero n
theorem peano_succ_inj_b (m n : Nat) (h : Nat.succ m = Nat.succ n) : m = n := Nat.succ.inj h

theorem classical_em_b (p : Prop) : p ∨ ¬ p := Classical.em p
noncomputable def choice_witness {α : Type u} (h : Nonempty α) : α := Classical.choice h

-- Notice Lean 4 reports `Classical.choice` for `Classical.em` (via Diaconescu's theorem),
-- without distinguishing `ax_3` (classical FOL) from `ax_ac` (set-theoretic Axiom of Choice)
-- or separating `BST`, `Z`, `Z_Reg`, `ZF`, and `ZFC`.
#print axioms peano_succ_inj_b
#print axioms classical_em_b
#print axioms choice_witness
