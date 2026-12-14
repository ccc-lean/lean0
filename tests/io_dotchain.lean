structure P where
  x : Nat
  y : Nat

structure Box where
  p : P
  name : String

def add (a b : Nat) : Nat := a + b
def inc (n : Nat) : Nat := n + 1
def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)

def main : IO Unit := do
  let b : Box := { p := { x := 3, y := 4 }, name := "bx" }
  IO.println s!"{b.p.x} {b.p.y} {b.name.length} {b.name.toUpper.length}"
  let xs := [3, 1, 2]
  IO.println s!"{xs.reverse.length} {xs.map inc} {xs.map (add 10)} {twice inc 5} {twice (add 3) 1}"
  IO.println s!"{xs.foldl add 0} {"abc".length} {"a,b".splitOn ","} {(xs.map inc).reverse}"
  let c := 'a'
  IO.println s!"{c.toNat.toUInt64} {"hey".toList.reverse.length}"
