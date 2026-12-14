-- Option/Except 單子
def safeDiv (a b : Nat) : Except String Nat :=
  if b == 0 then throw "div by zero" else pure (a / b)

def compute (a b c : Nat) : Except String Nat := do
  let x ← safeDiv a b
  let y ← safeDiv x c
  return x + y

def lookup (k : String) : List (String × Nat) → Option Nat
  | [] => none
  | (k', v) :: rest => if k == k' then some v else lookup k rest

def main : IO Unit := do
  match compute 100 5 2 with
  | .ok v => IO.println s!"ok {v}"
  | .error e => IO.println s!"error {e}"
  match compute 1 0 2 with
  | .ok v => IO.println s!"ok {v}"
  | .error e => IO.println s!"error {e}"
  let tbl := [("a", 1), ("b", 2)]
  IO.println (lookup "b" tbl)
  IO.println ((lookup "z" tbl).getD 0)
