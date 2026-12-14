structure Point where
  x : Nat
  y : Nat
def p : Point := { x := 1, y := 2, z := 3 }
def main : IO Unit := IO.println (toString p.x)
