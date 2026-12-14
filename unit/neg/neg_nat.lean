def f (n : Nat) : Nat := -n
def main : IO Unit := IO.println (toString (f 3))
