-- v3.26：∅、集合記法 {a, b}、@& 借用標記、⟨[…]⟩
class MySing (α : Type u) (β : Type v) [EmptyCollection β] [Insert α β] [Singleton α β] : Prop where
  ins_e (x : α) : (insert x ∅ : β) = singleton x

#check @MySing.ins_e
#check fun (β : Type) [EmptyCollection β] [Insert Nat β] [Singleton Nat β] => (insert 1 (insert 2 {3}) : β)
#check fun (β : Type) [Insert Nat β] [Singleton Nat β] => ({3, 4} : β)

structure Box where
  mk ::
  fn : Unit → Nat

protected def Box.get (x : @& Box) : Nat := x.fn ()

#check @Box.get

class MyEmpty (α : Type u) where
  myEmpty : α
instance : MyEmpty (List Nat) := ⟨[1, 2]⟩
theorem myEmpty_eq : (MyEmpty.myEmpty : List Nat) = [1, 2] := rfl
#check @myEmpty_eq
