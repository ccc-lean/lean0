-- v2.11：巢狀 match 的分支依欄位歸屬（與真 Lean 相同），字串字面值樣式
def pick (t : Nat) (st : List Nat) : Nat :=
  match t with
  | 0 => match st with
    | b :: _ => b
    | _ => 0
  | _ => 3

def op (t : String) (a b : Int) : Option Int :=
  match t with
  | "+" => some (a + b)
  | "-" => some (a - b)
  | "max" => some (max a b)
  | _ => none

def step (t : String) (st : List Int) : Option (List Int) := Id.run do
  match t with
  | "dup" => match st with
    | x :: r => return some (x :: x :: r)
    | _ => return none
  | "swap" => match st with
    | x :: y :: r => return some (y :: x :: r)
    | _ => return none
  | _ => return none

def report (t : Nat) (xs : List String) : IO Unit := do
  match t with
  | 0 => match xs with
    | [] => IO.println "empty"
    | x :: _ => IO.println s!"first {x}"
  | n => IO.println s!"t={n}"

def main : IO Unit := do
  IO.println [pick 0 [5], pick 0 [], pick 1 []]
  IO.println [op "+" 2 3, op "-" 2 3, op "max" 2 3, op "?" 2 3]
  IO.println [step "dup" [1, 2], step "swap" [1, 2], step "swap" [1], step "x" []]
  report 0 []
  report 0 ["a", "b"]
  report 2 []
  for (k, v) in [("x", 1), ("y", 2)] do
    if v == 2 then break
    IO.println s!"{k}={v}"
  IO.println ([3, 9, 4].foldl max 0, [3, 9, 4].foldl min 100)
