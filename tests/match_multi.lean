def a (x y : Nat) : Nat :=
  match x, y with
  | 0, 0 => 1
  | 0, _ => 2
  | _, _ => 3

def o : Option Nat := some 7

def b (o : Option Nat) (n : Nat) : Nat :=
  match o, n with
  | some x, 0 => x
  | none, 1 => 99
  | _, _ => 0

def c (x y : Nat) : Nat :=
  match x, y with
  | x, 0 => x
  | y, 1 => y + 10
  | _, _ => 0

def main : Nat := a 0 0 + a 0 5 + a 1 1 + b o 0 + b none 1 + b none 5 + c 5 1
