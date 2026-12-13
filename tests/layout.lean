def safeDiv (a b : Nat) : Option Nat := if b == 0 then none else some (a / b)

def compute (a b c : Nat) : Option Nat := do
  let x ← safeDiv a b
  let y ← safeDiv x c
  return y + 1

def pureDo (n : Nat) : Nat := Id.run do
  let m := n * 2
  let r := m
    + 1
  return r

def nested (n : Nat) : Nat :=
  (Id.run do let k := n + 1; return k * 2) + 1

def main : Nat :=
  (match compute 100 5 2 with | some v => v | none => 0)
    + (match compute 1 0 2 with | some v => v | none => 1000) + pureDo 3 + nested 4
