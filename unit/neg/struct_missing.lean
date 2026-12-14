structure Point where
  x : Nat
  y : Nat
def p : Point := { x := 1 }
def main : IO Unit := IO.println (toString p.x)
