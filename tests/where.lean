def f (x : Nat) : Nat := g x
where
  g (y : Nat) : Nat := y + 1

def h : Nat := a + b
where
  a : Nat := 1
  b : Nat := 2

def main : Nat := f 4 + h
