def f (x : Nat) : Nat := x + 1
def f (x : Nat) : Nat := x + 2
def main : IO Unit := IO.println (f 1)
