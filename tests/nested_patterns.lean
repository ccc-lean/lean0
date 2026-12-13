def deep (o : Option (Option Nat)) : Nat :=
  match o with
  | some (some x) => x + 100
  | some none => 50
  | none => 0

def pair (l : List Nat) : Nat :=
  match l with
  | [a, b] => a + b
  | _ => 0

def conspat (l : List Nat) : Nat :=
  match l with
  | x :: y :: rest => x * 100 + y * 10 + List.length rest
  | _ => 0

def two (o : Option Nat) (p : Option Nat) : Nat :=
  match o, p with
  | some x, some y => x + y
  | some _, none => 7
  | _, _ => 0

def main : Nat :=
  deep (some (some 7)) + deep (some none) + deep none
  + pair [3, 4] + pair [1, 2, 3]
  + conspat [1, 2, 3, 4] + conspat [5]
  + two (some 3) (some 4) + two (some 3) none + two none (some 9)
