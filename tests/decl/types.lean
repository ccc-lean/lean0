structure Pt where
  x : Nat
  y : Nat

inductive Col where
  | red | green

inductive Tr (α : Type) where
  | leaf : Tr α
  | node : Tr α → α → Tr α → Tr α

def Pt.sum (p : Pt) : Nat := p.x + p.y
def Col.isRed : Col → Bool
  | .red => true
  | .green => false
#check Pt.mk 1 2
#check @Tr.node

inductive E1 where
  | a
inductive E3 where
  | a | b | c
inductive E5 where
  | a | b | c | d | e
structure P2 (α : Type) where
  a : α
  b : Nat
inductive Sh where
  | c (r : Nat)
  | sq (a b : Nat)
inductive L where
  | nil
  | cons : Nat → L → L
structure Q where
  b : Bool
  s : String
  l : List Nat
  f : Nat → Nat
inductive On1 where
  | mk : Nat → On1
#check @Sh.sq
#check @P2.mk
#check @L.rec
#check Q.f
