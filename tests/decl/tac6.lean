-- v3.24：split（目標裡的 if／dite；照 Lean 的 findSplit?、byCasesDec、simpIfTarget）
theorem s1 (n : Nat) (p : Prop) [Decidable p] (h1 : p → n = 1) (h2 : ¬p → n = 2) : (if p then n else n + 1) ≠ 0 := by
  split
  · rename_i h; rw [h1 h]; decide
  · rename_i h; rw [h2 h]; decide
theorem s2 (a b : Nat) : (if a = b then a else b) = b ∨ a = b := by
  split
  · rename_i h; exact Or.inr h
  · exact Or.inl rfl
theorem s3 (c : Bool) : (if c = true then 1 else 2) + (if c = true then 1 else 2) ≤ 4 := by
  split <;> decide
theorem s4 (n : Nat) : (if _h2 : n = 0 then n + 0 else n) = n := by
  split
  · rfl
  · rfl
theorem s5 (a : Nat) : a ≤ 10 → (if a ≤ 10 then a else 10) ≤ 10 := by
  intro h
  split
  · exact h
  · exact h

#check @s3
#check @s5
