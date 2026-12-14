def f (c : Char) : Nat := c
def main : IO Unit := IO.println (toString (f (Char.ofNat 65)))
