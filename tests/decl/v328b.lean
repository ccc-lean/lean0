theorem cg1 (f : Nat → Nat) (a b : Nat) (h : a = b) : f a = f b := by
  congr

theorem cg3 (a b c d : Nat) (h1 : a = b) (h2 : c = d) : a + c = b + d := by
  congr

theorem ex1 (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := by
  ext x
  exact h x

theorem ex2 (f g : Nat → Nat → Nat) (h : ∀ x y, f x y = g x y) : f = g := by
  ext x y
  exact h x y

theorem sl1 (l : List Nat) : l <+: l := List.prefix_refl l

#check @cg1
#check @ex2
#check ∀ (a b : List Nat), a <+: b → a <:+: b
