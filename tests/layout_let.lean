def f (x : Nat) : Nat :=
  let y := x + 1
  let z := y * 2
  z + 1

def main : Nat := f 3
