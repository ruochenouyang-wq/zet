-- Self-contained Lean 4 Nat/Int algebraic laws & explicit coercion benchmark (no external Mathlib).

theorem nat_add_comm_b (a b : Nat) : a + b = b + a := Nat.add_comm a b
theorem nat_add_assoc_b (a b c : Nat) : (a + b) + c = a + (b + c) := Nat.add_assoc a b c
theorem nat_mul_comm_b (a b : Nat) : a * b = b * a := Nat.mul_comm a b

-- Explicit `Nat -> Int` coercion (`Int.ofNat`) is required because `Nat` and `Int` are distinct types.
theorem nat_to_int_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b :=
  (Int.natCast_add a b).symm

theorem int_add_comm_b (x y : Int) : x + y = y + x := Int.add_comm x y
theorem int_add_zero_b (x : Int) : x + 0 = x := Int.add_zero x
theorem int_add_neg_b (x : Int) : x + (-x) = 0 := Int.add_right_neg x
theorem int_neg_invol_b (x : Int) : -(-x) = x := Int.neg_neg x
theorem int_mul_comm_b (x y : Int) : x * y = y * x := Int.mul_comm x y

#print axioms nat_add_comm_b
#print axioms int_add_comm_b
#print axioms int_mul_comm_b
