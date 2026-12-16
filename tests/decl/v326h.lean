-- v3.26：[DecidableEq α] 當區域 instance（展開成 ∀ a b, Decidable (a = b)）、instance 的 where 給父類別的欄位
def f1 [DecidableEq α] (a : α) : Bool := a == a
def f2 {α : Type} [DecidableEq α] (a : α) : Bool := a == a
instance i3 {α : Type} [DecidableEq α] : Inhabited (BEq α) := ⟨inferInstance⟩
#check @f1
class MyRefl (α : Type u) [BEq α] : Prop where
  rfl {a : α} : (a == a) = true
class MyLawful (α : Type u) [BEq α] : Prop extends MyRefl α where
  eqOf : {a b : α} → a == b → a = b
instance [DecidableEq α] : MyLawful α where
  eqOf := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _
#check (inferInstance : MyLawful Nat)
