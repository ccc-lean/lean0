import Util

def sumDoubled (xs : List Nat) : Nat :=
  List.foldl (fun a b => a + double b) 0 xs
