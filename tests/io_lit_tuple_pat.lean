def f (x : Nat × Bool) : String :=
  match x with
  | (0, true) => "H"
  | _ => "m"

def g (x : Nat × (Nat × Bool)) : String :=
  match x with
  | (_, (0, true)) => "H"
  | _ => "m"

def k (x : Nat × (Nat × Bool)) : String :=
  match x with
  | (_, (_, true)) => "H"
  | _ => "m"

def main : IO Unit := do
  IO.println (match ((0 : Nat), false) with
    | (0, true) => "A"
    | (_, b) => if b then "B" else "C")
  IO.println (f (0, true) ++ f (0, false) ++ f (1, true) ++ " " ++ g (5, (0, true)) ++ g (5, (0, false)) ++ g (5, (1, true)) ++ " " ++ k (5, (0, true)) ++ k (5, (0, false)))
