-- Self-contained Lean 4 Cantor & axiom-observability benchmark (no external Mathlib).

theorem cantor_classical {α : Type u} (f : α → α → Prop) :
    ∃ d : α → Prop, ∀ x : α, f x ≠ d := by
  refine ⟨fun x => ¬ f x x, ?_⟩
  intro x h
  have h1 : f x x → ¬ f x x := fun hf => (congrFun h x).mp hf
  have h2 : ¬ f x x → f x x := fun hnf => (congrFun h x).mpr hnf
  by_cases hc : f x x
  · exact h1 hc hc
  · exact hc (h2 hc)

theorem cantor_no_choice {α : Type u} (f : α → α → Prop) :
    ∃ d : α → Prop, ∀ x : α, f x ≠ d := by
  refine ⟨fun x => ¬ f x x, ?_⟩
  intro x h
  have h1 : f x x → ¬ f x x := fun hf => (congrFun h x).mp hf
  have h2 : ¬ f x x → f x x := fun hnf => (congrFun h x).mpr hnf
  have hnf : ¬ f x x := fun hf => h1 hf hf
  exact hnf (h2 hnf)

theorem russell_pred : ¬ ∃ (R : (Prop → Prop) → Prop), ∀ p : Prop → Prop, R p ↔ ¬ p (R p) := by
  rintro ⟨R, hR⟩
  have h := hR (fun q => q)
  exact (fun hnf => hnf (h.mpr hnf)) (fun hf => h.mp hf hf)

#print axioms cantor_classical
#print axioms cantor_no_choice
#print axioms russell_pred
