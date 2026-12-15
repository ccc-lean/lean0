-- v3.4 使用者的 inductive／structure 寫成 kernel 常數（真 Lean import 後能 match、結構遞迴、{ x := … }）
inductive Color where
  | red | green | blue

structure P where
  x : Nat
  s : String

structure W where
  n : Nat

structure Box (a : Type) where
  v : a

inductive T where
  | leaf
  | node (l : T) (v : Nat) (r : T)

inductive Tr2 (a : Type) (b : Type) where
  | leaf
  | node (l : Tr2 a b) (v : a) (w : b) (r : Tr2 a b)

inductive A (a : Type) where
  | z
  | one (x : A a) (v : a)
  | three (p : A a) (q : Nat) (r : A a) (s : A a)

mutual
inductive Ev where
  | z
  | s (o : Od)
inductive Od where
  | s (e : Ev)
end

structure S (a : Type) where
  c : Char
  b : Bool
  u8 : UInt8
  u64 : UInt64
  col : Color
  w : W
  e : Except String Nat
  f : Nat → a
  un : Unit
  xs : List a
  bx : Box Char

def colNum (c : Color) : Nat :=
  match c with
  | Color.red => 1
  | Color.green => 2
  | Color.blue => 3

def tsum (t : T) : Nat :=
  match t with
  | T.leaf => 0
  | T.node l v r => tsum l + v + tsum r

mutual
def evN (e : Ev) : Nat :=
  match e with
  | Ev.z => 0
  | Ev.s o => odN o + 1

def odN (o : Od) : Nat :=
  match o with
  | Od.s e => evN e + 1
end

def nextC (c : Color) : Color :=
  match c with
  | Color.red => Color.green
  | Color.green => Color.blue
  | Color.blue => Color.red

def mkTree (n : Nat) : T :=
  match n with
  | 0 => T.leaf
  | k + 1 => T.node (mkTree k) n T.leaf

def mkP (n : Nat) : P := { x := n * 2, s := "p" ++ toString n }

def pDesc (p : P) : String := p.s ++ "=" ++ toString p.x

def ts (xs : List T) : Nat :=
  match xs with
  | [] => 0
  | t :: r => tsum t + ts r

def main : IO Unit := do
  let p : P := { x := 3, s := "hi" }
  IO.println (p.s ++ toString (p.x + colNum Color.blue))
  IO.println (toString (tsum (T.node (T.node T.leaf 1 T.leaf) 2 T.leaf)))
  IO.println (toString (evN (Ev.s (Od.s (Ev.s (Od.s Ev.z))))))
  IO.println (pDesc (mkP 4) ++ " " ++ toString (colNum (nextC Color.blue)) ++ " " ++ toString (ts [mkTree 3, mkTree 2]))
