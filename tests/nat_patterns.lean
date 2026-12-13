def f (n : Nat) : Nat :=
  match n with
  | 0 => 10
  | 1 => 20
  | _ => 30

def g (n : Nat) : Nat :=
  match n with
  | 0 => 100
  | k => k + 1

def main : Nat := f 0 + f 1 + f 5 + g 7
