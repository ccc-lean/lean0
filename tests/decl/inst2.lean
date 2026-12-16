class RC (f : Nat → Nat) : Prop where
  rs : ∀ a, f a = f a
class LC (f : Nat → Nat) : Prop extends RC f where
  le : ∀ a, f a = f a → True
instance : RC id := ⟨fun _ => rfl⟩
instance : LC id where
  le _ _ := trivial
class P1 (α : Type) where
  a : α
class P2 (α : Type) extends P1 α where
  b : α
instance : P1 Nat := ⟨3⟩
instance : P2 Nat where
  b := 4
