-- v2.9 新功能：Except、deriving BEq、instance 位置形式、do 中的 match、元組重新賦值
inductive Color where
  | red | green | blue
  deriving BEq

structure P2 where
  x : Nat
  y : Nat
  deriving BEq

inductive Tok where
  | num (n : Nat)
  | op (c : String)
  deriving BEq

class Greet (α : Type) where
  greet : α → String

instance : Greet Color := ⟨fun c => if c == Color.red then "hi red" else "hi other"⟩

def parseNat (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw ("bad: " ++ s)

def addStr (a b : String) : Except String Nat := do
  let x ← parseNat a
  let y ← parseNat b
  if y == 0 then throw "zero"
  return x + y

def showE (r : Except String Nat) : String :=
  match r with
  | .ok v => "ok " ++ toString v
  | .error e => "error " ++ e

def firstBig (xs : List Nat) : Option Nat := do
  let h ← xs.head?
  if h > 10 then pure h else none

def classify (n : Nat) : String := Id.run do
  let mut out := ""
  match n % 3 with
  | 0 => out := "fizz"
  | 1 => out := "one"
  | _ => out := "two"
  return out

def fibPair (n : Nat) : Nat × Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for _ in [0:n] do
    (a, b) := (b, a + b)
  return (a, b)

def down : Nat → List Nat
  | 0 => [0]
  | n + 1 => (n + 1) :: down n

def main : IO Unit := do
  IO.println (Color.red == Color.red, Color.red == Color.blue)
  IO.println ({ x := 1, y := 2 : P2 } == { x := 1, y := 2 }, ({ x := 1, y := 2 } : P2) == { x := 2, y := 2 })
  IO.println (Tok.num 3 == Tok.num 3, Tok.num 3 == Tok.op "+", [Tok.op "+"] == [Tok.op "+"])
  IO.println (Greet.greet Color.red)
  IO.println (showE (addStr "3" "4"))
  IO.println (showE (addStr "3" "x"))
  IO.println (showE (addStr "3" "0"))
  IO.println (firstBig [20, 1], firstBig [2], firstBig [])
  IO.println (classify 3 ++ " " ++ classify 4 ++ " " ++ classify 5)
  IO.println (fibPair 10)
  IO.println (down 3)
