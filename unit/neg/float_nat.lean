def f (x : Float) (n : Nat) : Float := x * n
def main : IO Unit := IO.println (toString (f 1.5 2))
