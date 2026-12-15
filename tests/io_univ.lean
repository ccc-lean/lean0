-- v3.6 自動繫結的型別變數：與真 Lean 一樣成為 universe 多型（{α : Type u_1}、{α : Sort u_1}）
inductive Box (α : Type) where
  | mk : α → Box α

def uLen (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | _ :: r => 1 + uLen r

def uId (x : α) : α := x

def uApply (f : α → β) (x : α) : β := f x

def uPairs (xs : List (α × β)) : Nat := uLen xs

def uFst (p : Nat × α) (_d : α) : α :=
  match p with
  | (_, a) => a

def uUnbox (b : Box α) (_d : α) : α :=
  match b with
  | Box.mk x => x

def uMap (xs : List α) (f : α → β) : List β :=
  match xs with
  | [] => []
  | x :: r => f x :: uMap r f

def uOr (_x : Option α) (y : β) : β := y

def uFixed {α : Type} (x : α) : α := x

def uHead (xs : List α) : Option α :=
  match xs with
  | [] => none
  | x :: _ => some x

def main : IO Unit := do
  IO.println s!"{uLen [1, 2, 3]} {uId 5} {uApply (fun x => x + 1) 1} {uPairs [(1, 2), (3, 4)]}"
  IO.println s!"{uFst (1, 7) 0} {uUnbox (Box.mk 9) 0} {uMap [1, 2] (fun x => x * 3)} {uOr (some 1) 4} {uFixed 8} {uHead [6, 7]}"
