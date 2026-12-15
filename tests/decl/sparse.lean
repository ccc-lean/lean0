-- v3.12 sparse casesOn：只列出部分建構子、其餘用萬用 pattern 的 match（Lean 的 mkSparseCasesOn，同檔重用）
def f (o : Option Nat) : Nat :=
  match o with
  | some x => x
  | _ => 0
def g (o : Option Nat) : Bool :=
  match o with
  | some _ => true
  | _ => false
def h (xs : List Nat) : Nat :=
  match xs with
  | x :: _ => x
  | _ => 7
def k (n : Nat) : Nat :=
  match n with
  | n+1 => n
  | _ => 0
def p (a b : Option Nat) : Nat :=
  match a, b with
  | some x, some y => x + y
  | none, _ => 1
  | _, _ => 2
inductive C where
  | a | b | c
def q (x : C) : Nat :=
  match x with
  | C.b => 1
  | _ => 0
def r (x y : C) : Bool :=
  match x, y with
  | C.a, C.a => true
  | C.b, C.b => true
  | _, _ => false
#check @p
#check @r
