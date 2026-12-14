inductive Shape where
  | rect : Nat → Nat → Shape
def area : Shape → Nat
  | .rect w => w
def main : IO Unit := IO.println s!"{area (.rect 2 3)}"
