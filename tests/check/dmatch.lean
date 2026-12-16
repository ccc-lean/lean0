-- v3.20：依值 match（index 是 n+1 的 Vec 只剩 cons 一種情況；cons 的隱式 n 成為 pattern 變數）
inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n+1)

def Vec.head : Vec α (n+1) → α
  | .cons a _ => a

def Vec.tail : Vec α (n+1) → Vec α n
  | .cons _ v => v

def Vec.map (f : α → β) : Vec α n → Vec β n
  | .nil => .nil
  | .cons a v => .cons (f a) (Vec.map f v)

#check @Vec.head
#check @Vec.head.match_1
#check @Vec.tail
#check @Vec.map
#check @Vec.map.match_1
