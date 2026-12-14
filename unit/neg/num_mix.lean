def f (a : UInt8) (b : Nat) : UInt8 := a + b
def main : IO Unit := IO.println (toString (f 1 2))
