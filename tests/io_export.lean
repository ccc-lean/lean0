def shout (s : String) : String := s ++ "!"

def isBig (n : Nat) : Bool := n > 100

def flipB (b : Bool) : Bool := !b

def nextCh (c : Char) : Char := Char.ofNat (c.toNat + 1)

def evens (xs : List Nat) : List Nat := xs.filter (fun x => x % 2 == 0)

def firstBig (xs : List Nat) : Option Nat := xs.find? (fun x => x > 10)

def total (a : Array Nat) : Nat := a.foldl (fun s x => s + x) 0

def mkArr (n : Nat) : Array Nat := (List.range n).toArray

def join (xs : List String) (sep : String) : String := String.intercalate sep xs

def main : IO Unit := do
  IO.println (shout "hi")
  IO.println (toString (total (mkArr 5)))
