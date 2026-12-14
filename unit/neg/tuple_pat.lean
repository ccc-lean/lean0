def f (p : Nat × Nat) : Nat :=
  match p with
  | (a, b, c) => a + b + c
def main : IO Unit := IO.println s!"{f (1, 2)}"
