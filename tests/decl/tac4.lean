def dbl (n : Nat) : Nat := n + n
def tw (f : Nat → Nat) (x : Nat) : Nat := f (f x)
theorem u1 (a : Nat) : dbl a = a + a := by
  unfold dbl
  rfl
theorem u2 (a : Nat) : tw dbl a = dbl a + dbl a := by
  unfold tw
  rfl
theorem u3 (a : Nat) : tw dbl a = (a + a) + (a + a) := by
  unfold tw dbl
  rfl
theorem h1 (f : Nat → Nat) (a : Nat) (h : ∀ y, f y = y) : f (a + 1) = a + 1 := by
  generalize a + 1 = b
  exact h b
theorem h2 (f : Nat → Nat) (a : Nat) (h : ∀ y, f y = y) : f (a + 1) = a + 1 := by
  generalize hb : a + 1 = b
  exact h b
theorem g1 (p q : Prop) (hq : q) : p ∨ q := by
  right
  exact hq
theorem g2 (p q : Prop) (hp : p) : p ∨ q := by
  left; exact hp
theorem g3 (a b : Nat) (h : a = b) : b = a := by
  revert h
  intro h2
  exact h2.symm
theorem g5 (p : Prop) (hp : p) : p ∧ p := by
  constructor
  (exact hp)
  exact hp
structure C where
  v : Nat
instance : LT C := ⟨fun a b => a.v < b.v⟩
instance : LE C := ⟨fun a b => a.v ≤ b.v⟩
@[simp] protected theorem C.not_lt {a b : C} : ¬ a < b ↔ b ≤ a := Nat.not_lt
@[simp] protected theorem C.le_refl (a : C) : a ≤ a := Nat.le_refl _
@[simp] protected theorem C.lt_irrefl (a : C) : ¬ a < a := by simp
#check @u3
#check @h2
#check @g3
#check @C.lt_irrefl
