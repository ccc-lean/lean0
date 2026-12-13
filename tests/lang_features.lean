/- 块注释：
   可以跨多行 -/
section Demo

@[inline] def add (a b : Nat) : Nat := a + b

private def classify (n : Nat) : Nat :=
  if n == 0 then 10
  else if n <= 3 && n != 2 then 20
  else if n >= 7 || n > 100 then 30
  else 40

def scaled (x : Nat) : Nat :=
  let y := x * 2; let z := y + 1; z * z

def shadow (x : Nat) : Nat :=
  let x := x + 1; x * 10

def pick (p : Bool) (a b : Nat) : Nat := if p then a else b

def big (n : Nat) (ok : Bool) : Nat := if ok && n > 5 then n - 5 else 0

end Demo

def main : Nat :=
  add 3 4 + classify 0 + classify 3 + classify 2 + classify 9
    + scaled 5 + shadow 4 + pick (1 == 1) 5 6 + big 9 true + big 9 false
    + (if 2 >= 2 && 3 != 3 then 1000 else 2000)
