-- v3.5 匯出多型函式（隱式型別參數）與函式型別的參數，給真 Lean 匯入呼叫
inductive Tree (α : Type) where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α

def myLen {α : Type} (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | _ :: r => 1 + myLen r

def myId {α : Type} (x : α) : α := x

def swapL {α β : Type} (_xs : List α) (ys : List β) : List β := ys

def applyN (f : Nat → Nat) (n : Nat) (x : Nat) : Nat :=
  match n with
  | 0 => x
  | k + 1 => applyN f k (f x)

def myMap {α β : Type} (f : α → β) (xs : List α) : List β :=
  match xs with
  | [] => []
  | x :: r => f x :: myMap f r

def keepIf {α : Type} (p : α → Bool) (xs : List α) : List α :=
  match xs with
  | [] => []
  | x :: r => if p x then x :: keepIf p r else keepIf p r

def Tree.size {α : Type} (t : Tree α) : Nat :=
  match t with
  | Tree.leaf => 0
  | Tree.node l _ r => l.size + 1 + r.size

def Tree.insertL {α : Type} (t : Tree α) (x : α) : Tree α :=
  match t with
  | Tree.leaf => Tree.node Tree.leaf x Tree.leaf
  | Tree.node l y r => Tree.node (l.insertL x) y r

def Tree.toList {α : Type} (t : Tree α) : List α :=
  match t with
  | Tree.leaf => []
  | Tree.node l x r => l.toList ++ [x] ++ r.toList

def eqA {α : Type} [BEq α] (a b : α) : Bool := a == b

def firstOr {α : Type} (xs : List α) (d : α) : α :=
  match xs with
  | [] => d
  | x :: _ => x

def main : IO Unit := do
  IO.println s!"{myLen [1, 2, 3]} {myMap (fun x => x + 1) [1, 2]} {Tree.size ((Tree.leaf.insertL 3).insertL 4)}"
  IO.println s!"{keepIf (fun x => x > 2) [1, 2, 3, 4]} {applyN (fun x => x * 3) 4 1} {firstOr ([] : List Nat) 7}"
  IO.println s!"{Tree.toList ((Tree.leaf.insertL "a").insertL "b")} {myId "id"} {swapL [1] [true]}"
