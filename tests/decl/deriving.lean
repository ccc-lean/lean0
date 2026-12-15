-- v3.12：deriving（BEq、Hashable、Repr、Inhabited）
inductive Color where
  | red | green | blue
  deriving BEq, Repr, Inhabited, Hashable
structure Pt where
  x : Nat
  y : Nat
  deriving BEq, Repr, Hashable
inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)
  deriving BEq, Repr, Inhabited, Hashable
inductive Lst (α : Type) where
  | nil
  | cons (h : α) (t : Lst α)
  deriving Repr, BEq, Hashable, Inhabited
structure Box (α : Type) where
  val : α
  tag : String
  deriving Repr, BEq
namespace N
inductive T where
  | a | b
  deriving Repr, BEq
end N
inductive A.B where
  | p (n : Nat)
  | q
  deriving Repr, Inhabited
structure Cfg where
  n : Nat := 5
  ok : Bool
  deriving Inhabited
inductive Sh where
  | c (r : Nat)
deriving instance BEq, Repr for Sh
#check @instBEqColor
#check @instReprTree
#check @instHashableLst
#check @instBEqBox
#check @N.instReprT
#check @A.instReprB
#check @instInhabitedCfg
#check @instBEqSh
