def f (o : Option Nat) : Nat :=
  match o with
  | some x, 3 => x
  | _ => 0
def main : Nat := 0
