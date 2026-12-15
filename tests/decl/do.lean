-- v3.12 do 記法：照 Lean 新的 do elaborator（CPS、join point、for/ForIn、mut、return/break/continue、(← e)）
def d1 (x : Option Nat) : Option Nat := do
  let y ← x
  return y + 1
def d2 : Id Nat := do
  let mut s := 0
  s := s + 1
  return s
def d3 (n : Nat) : IO Unit := do
  IO.println s!"n = {n}"
  pure ()
def d4 (xs : List Nat) : Id Nat := do
  let mut s := 0
  for x in xs do
    s := s + x
  return s
def e1 (n : Nat) : Id Nat := do
  let mut s := n
  if s > 3 then
    s := s + 1
  else
    s := s + 2
  return s
def e2 (n : Nat) : Option Nat := do
  if n == 0 then
    none
  let k ← some (n - 1)
  pure k
def e3 (x : Option Nat) : Option Nat := do
  let y := (← x) + 1
  return y
def e4 (xs : List Nat) : Id Nat := do
  for x in xs do
    if x > 5 then
      return x
  return 0
def e5 (n : Nat) : IO Nat := do
  let r ← pure n
  IO.println "hi"
  return r
def e6 (n : Nat) : Id Nat := do
  let x := n + 1
  let y : Nat := x * 2
  pure (x + y)
def f1 (xs : List Nat) : Id Nat := do
  let mut a := 0
  let mut b := 1
  for x in xs do
    a := a + x
    b := b * x
  return a + b
def f2 (xs : List Nat) : Id Nat := do
  let mut a := 0
  for x in xs do
    if x == 3 then
      break
    if x == 1 then
      continue
    a := a + x
  return a
def f3 (xs : List Nat) : Id Nat := do
  let mut a := 0
  for x in xs do
    if x > 10 then
      return a
    a := a + x
  return a
def f4 (n : Nat) : Id Nat := do
  if n == 0 then
    return 1
  let m := n * 2
  return m
def f5 (n : Nat) : Id Nat := do
  if n == 0 then
    pure 1
  else if n == 1 then
    pure 2
  else
    pure 3
def f6 (n : Nat) : Id Nat := do
  let mut r := n
  unless n > 5 do
    r := r + 10
  return r
def f7 (x : Option Nat) : Option Nat := do
  if (← x) > 3 then
    return 0
  pure 1
def f8 (x : Option Nat) : Option Nat := do
  let mut r := 0
  r ← x
  let y : Nat ← x
  return r + y
def f9 (n : Nat) : IO Unit := do
  let mut i := 0
  for _x in [1, 2, 3] do
    i := i + 1
    IO.println s!"{i}"
  if i > n then
    IO.println "big"
def f10 (n : Nat) : Id Nat := do
  if _h : n > 0 then
    pure (n - 1)
  else
    pure 0
def k1 (xss : List (List Nat)) : Id Nat := do
  let mut t := 0
  for xs in xss do
    for x in xs do
      if x == 7 then
        return x
      t := t + x
  return t
def k2 (n : Nat) : StateM Nat Unit := do
  let s ← get
  set (s + n)
  modify (fun x => x * 2)
def k3 (xs : List String) : IO Nat := do
  let mut c := 0
  for x in xs do
    if x.length > 3 then
      IO.println x
      c := c + 1
  return c
def k4 (n : Nat) : Except String Nat := do
  if n > 100 then
    throw "too big"
  let r := n + 1
  pure r
def k5 (n : Nat) : Id Nat := do
  let mut x := n
  let mut y := 0
  if x > 2 then
    x := x - 1
    y := 5
  else
    y := 7
  return x + y
def k6 (o : Option Nat) : Id Nat := do
  let r ← match o with
    | some v => pure v
    | none => pure 0
  return r
def main : IO Unit := do
  IO.println "hello"
  let n ← k3 ["a", "abcd"]
  IO.println s!"{n}"
#check @k1
#check @k2
#check @k3
#check @k6
