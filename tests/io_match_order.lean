-- v3.16：「_」列寫在建構子列之前時，match 要保持由上到下的順序
def f (xs : List (Nat × (Nat × Nat))) : Nat :=
  match xs with
  | [] => 0
  | [(v, _)] => v
  | (v, (t, l)) :: r => v + t + l + 100 * r.length

def f3 (xs : List (Nat × (Nat × Nat))) : Nat :=
  match xs with
  | [] => 0
  | [(v, w)] => v + w.1
  | (v, (t, l)) :: r => v + t + l + 100 * r.length

def g (a : Option Nat) (b : Option Nat) : Nat :=
  match a, b with
  | some x, none => x
  | y, some z => (match y with | some w => w * 10 + z | none => z)
  | none, none => 7

def h (xs : List Nat) : String :=
  match xs with
  | [_] => "one"
  | x :: y :: _ => toString (x + y)
  | _ => "none"

def main : IO Unit := do
  IO.println (toString (f [(1, (2, 3)), (4, (5, 6))]))
  IO.println (toString (f [(1, (2, 3))]))
  IO.println (toString (f3 [(1, (2, 3)), (4, (5, 6))]))
  IO.println (toString (f3 [(1, (2, 3))]))
  IO.println (toString (g (some 3) none))
  IO.println (toString (g (some 3) (some 4)))
  IO.println (toString (g none (some 4)))
  IO.println (toString (g none none))
  IO.println (h [5])
  IO.println (h [5, 6, 7])
  IO.println (h [])
