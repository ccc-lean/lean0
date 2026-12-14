structure Pt where
  x : Nat
  y : Nat

def g (p : Pt) : String := match p with
  | ⟨a, b⟩ => a ++ b
def main : IO Unit := IO.println (g ⟨1, 2⟩)
