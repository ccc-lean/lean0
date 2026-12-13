def total (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => x + total rest

def len (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | _ :: rest => 1 + len rest

def firstOr (o : Option Nat) (d : Nat) : Nat :=
  match o with
  | some x => x
  | none => d

def pickOpt (n : Nat) : Option Nat := if n > 2 then some (n * 10) else none

def charVal (c : Char) : Nat := if c == 'a' then 1 else Char.toNat c

def greet : Nat := if "ab" ++ "c" == "abc" then 1 else 0

def main : Nat :=
  total [1, 2, 3] + len (1 :: 2 :: []) + firstOr (pickOpt 5) 0
    + firstOr (pickOpt 1) 7 + charVal 'b' + charVal 'a' + greet
