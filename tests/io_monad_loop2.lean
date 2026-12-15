def firstBig (xs : List Nat) : Option Nat := do
  for x in xs do
    if x > 10 then return x
  none

def validate (xs : List Int) : Except String Int := do
  let mut total := 0
  for x in xs do
    if x < 0 then throw s!"negative {x}"
    if x == 99 then return 99
    total := total + x
  return total

def nested (xss : List (List Nat)) : Option Nat := do
  let mut acc := 0
  for xs in xss do
    for x in xs do
      if x == 0 then return 1000
      acc := acc + x
  pure acc

def whileOpt (n : Nat) : Option Nat := do
  let mut i := 0
  let mut s := 0
  while i < n do
    let v ← (if i == 7 then none else some i)
    s := s + v
    i := i + 1
  return s

def early (c : Bool) : Option Nat := do
  if c then return 5
  let y ← some 3
  pure y

def main : IO Unit := do
  IO.println [early true, early false]
  IO.println [firstBig [1, 20, 30], firstBig [1, 2]]
  for t in [[1, 2], [1, -1], [1, 99, -5]] do
    match validate t with
    | .ok v => IO.println s!"ok {v}"
    | .error e => IO.println s!"error {e}"
  IO.println [nested [[1, 2], [3]], nested [[1], [0, 5]]]
  IO.println [whileOpt 5, whileOpt 9]
