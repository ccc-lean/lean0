universe u v
class C1 (α : Sort u) (β : outParam (Sort v)) where
  coe : α → β
class C2 (α : semiOutParam (Sort u)) (β : Sort v) where
  coe : α → β
class C3 (α : Type u) (β : outParam (Type v)) where
  f : α → β
class D1 (α : Sort u) (a : α) (β : Sort v) where
  coe : β
class E1 (n : Nat) (f : Nat → Nat) (m : Type → Type) (p : Prop) (h : p) (P : Nat → Prop) where
  coe : Nat
inductive I2 (α : outParam Type) where
  | a : α → I2 α
  | b : I2 α → I2 α
instance : C1 α α where coe a := a
instance [C1 α β] : C3 (Option α) (Option β) where f x := x.map C1.coe
def k3 {m : Type → Type} [Monad m] {α β : Type} [∀ a, D1 α a β] (x : m α) : m β := do
  let a ← x
  pure (D1.coe a)
def k4 [D1 Nat 1 Nat] (l : List Nat) : List Nat := l.map fun _ => D1.coe 1
#check @D1.coe
#check @E1.coe
#check @C1.coe
