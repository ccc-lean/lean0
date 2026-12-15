def chk (n : Nat) : Except String Nat := if n > 2 then .error s!"big {n}" else .ok n

def sumAll (xs : List Nat) : Except String Nat := do
  let mut s := 0
  for x in xs do
    let v ← chk x
    s := s + v
  return s

def sumOpt (xs : List Nat) : Option Nat := do
  let mut s := 0
  for x in xs do
    let v ← (if x > 2 then none else some x)
    s := s + v
  return s

def main : IO Unit := do
  match sumAll [1, 2] with
  | .ok v => IO.println s!"ok {v}"
  | .error e => IO.println s!"err {e}"
  match sumAll [1, 5, 2] with
  | .ok v => IO.println s!"ok {v}"
  | .error e => IO.println s!"err {e}"
  IO.println [sumOpt [1, 2], sumOpt [1, 5]]
