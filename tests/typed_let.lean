def f (n : Nat) : Nat :=
  let x : Nat := 5
  if h : n == 0 then x
  else
    match h2 : n with
    | 1 => 20
    | _ => n

def main : Nat := f 0 + f 1 + f 2
