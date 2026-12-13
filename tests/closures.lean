def base : Nat := 100

def useBase (base : Nat) : Nat := base + 1

def twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)

def addN (n : Nat) : Nat → Nat := fun x => x + n

def shadowF (x : Nat) : Nat :=
  let x := x + 1; let h := fun y => x * y; h 3

def main : Nat :=
  twice (fun y => y * 3) 2 + addN 10 5 + (let k := 4; let g := fun a b => a * k + b; g 1 2) + shadowF 5 + useBase 1
