-- v3.12：結構欄位預設值與結構實例
structure Q where
  x : Nat := 5
  y : Bool
structure R (α : Type) where
  a : α
  n : Nat := 3
  m : Nat := n + 1
  l : List α := [a]
structure W where
  q : Q
  z : Nat
def f (q : Q) : Nat := q.x
def q1 : Q := { y := true }
def q2 (q : Q) : Q := { q with x := 1 }
def q3 (q : Q) : Q := { q with y := false, x := 2 }
def q4 : Q := { x := 3, y := false : Q }
def q5 (x : Nat) : Q := { x, y := true }
def r1 : R Nat := { a := 2 }
def r2 : R Nat := { a := 2, n := 7 }
def r3 (r : R Nat) : R Nat := { r with n := 7 }
def w1 (w : W) : Q := { w.q with x := 1 }
def w2 (w : W) : W := { w with z := 2 }
def a1 : Nat := f { y := true }
def a2 : List Q := [{ y := true }, { x := 0, y := false }]
instance : Inhabited Q := { default := { y := false } }
namespace M
structure S where
  k : Nat := 1
def s1 : S := {}
end M
#check @Q.x._default
#check @R.m._default
#check @r1
#check @w1
#check @M.s1
