-- v3.26：class 標頭剩下的 universe 變成參數、Prop class 的 extends、換行的標頭
class RB (α) [BEq α] : Prop where
  protected rfl {a : α} : a == a
#check @RB.rfl
class LB (α : Type u) [BEq α] : Prop extends RB α where
  eq_of_beq : {a b : α} → a == b → a = b
#check @LB.eq_of_beq
class LS (α : Type u) (β : Type v) [EmptyCollection β] [Insert α β] [Singleton α β] :
    Prop where
  insert_empty_eq (x : α) : (insert x ∅ : β) = singleton x
#check @LS.insert_empty_eq
