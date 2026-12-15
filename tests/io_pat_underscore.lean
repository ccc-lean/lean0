def f : List Nat → Nat
  | [] => 0
  | _x :: _rest => 1
def main : IO Unit := IO.println [f [], f [3]]
