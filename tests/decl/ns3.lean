namespace A
def helper := 3
structure _root_.B (γ : Type u) where
  x : γ
  n : Nat := helper
end A
inductive C where
  | a
namespace A
inductive _root_.D where
  | p (c : C)
end A
#check B.mk
def Bq.x := 1
namespace A
def _root_.Bq.foo : Nat := helper
end A
