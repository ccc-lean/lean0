def o : Option Nat := some 3

def a : Nat :=
  match o with
  | some x => x
  | none => 0

def add : Nat :=
  let g := fun (x : Nat) (y : Nat) => (x + y)
  g 1 2

def anon : Nat :=
  have : Nat := 4
  this

def sh : Nat :=
  let f := show Nat -> Nat from fun x => x + 1
  f 6

def q : Nat := if let none := o then 1 else 2

def k : Nat := @a

def ml : Nat :=
  let x := 10
  let y := 20
  x + y

def main : Nat := a + add + anon + sh + q + k + ml
