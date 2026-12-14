def f (c : Char) : Char := c + 1
def main : IO Unit := IO.println (toString (f (Char.ofNat 65)))
