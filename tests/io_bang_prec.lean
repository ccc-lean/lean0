-- `!` 的優先序與 Lean 相同：運算元包含函式套用、==、::、++，不包含 && 與 ||
def bs (xs : List Bool) : List Bool := xs
def f (a b : Bool) : Bool := !a == b
def g (n : Nat) : Bool := !n == 3 && true
def h (xs : List Nat) : Bool := !xs.isEmpty || false
def k (a : Bool) (xs : List Bool) : Bool := !(a :: xs).isEmpty
def m (n : Nat) : Bool := !n + 1 == 4
def isZ (n : Nat) : Bool := n == 0
def q (n : Nat) : Bool := !isZ n && true
def main : IO Unit :=
  IO.println (toString [f true false, f false false, g 3, g 4, h [], h [1], k true [], m 3, m 2, q 0, q 5])
