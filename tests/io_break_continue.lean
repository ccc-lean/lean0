-- v2.10 for／while 迴圈的 break 與 continue
def firstOver (xs : List Nat) (m : Nat) : Nat := Id.run do
  let mut r := 0
  for x in xs do
    if x > m then
      r := x
      break
  return r

def sumOdd (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    if i % 2 == 0 then continue
    s := s + i
  return s

def countUntilZero (xs : Array Nat) : Nat := Id.run do
  let mut i := 0
  let mut c := 0
  while i < xs.size do
    let v := xs[i]!
    i := i + 1
    if v == 0 then break
    if v > 100 then continue
    c := c + 1
  return c

def pairs (n : Nat) : List (Nat × Nat) := Id.run do
  let mut acc : List (Nat × Nat) := []
  for i in [0:n] do
    for j in [0:n] do
      if j > i then break
      if (i + j) % 2 == 1 then continue
      acc := acc ++ [(i, j)]
  return acc

def find (xs : List Nat) (t : Nat) : Option Nat := Id.run do
  let mut i := 0
  for x in xs do
    if x == 99 then break
    if x == t then return some i
    i := i + 1
  return none

def tally (xs : List Int) : IO Int := do
  let mut s : Int := 0
  for x in xs do
    if x < 0 then continue
    if x > 50 then
      IO.println "big"
      break
    s := s + x
  return s

def main : IO Unit := do
  IO.println (toString (firstOver [3, 8, 2, 15, 20] 10))
  IO.println (toString (sumOdd 10))
  IO.println (toString (countUntilZero #[5, 200, 7, 0, 9]))
  IO.println (toString (pairs 4))
  for w in ["a", "skip", "b", "stop", "c"] do
    if w == "skip" then continue
    if w == "stop" then break
    IO.println w
  IO.println "done"
  IO.println (toString (find [1, 2, 3, 4] 3))
  IO.println (toString (find [1, 99, 3, 4] 3))
  let t ← tally [5, -2, 10, 60, 7]
  IO.println (toString t)
