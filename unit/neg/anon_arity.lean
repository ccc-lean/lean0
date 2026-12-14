structure Pt where
  x : Nat
  y : Nat

def f : Pt := ⟨1, 2, 3⟩
def main : IO Unit := IO.println (toString f.x)
