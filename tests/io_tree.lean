-- v2.6：帶參數的 inductive（箭頭簽名）、前置點建構子、方程式風格定義、n+k 樣式、隱式參數、希臘字母型別變數
inductive Tree (α : Type) where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α

def Tree.size : Tree α → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

def Tree.insert (t : Tree Nat) (x : Nat) : Tree Nat :=
  match t with
  | .leaf => .node .leaf x .leaf
  | .node l v r => if x < v then .node (l.insert x) v r else .node l v (r.insert x)

def Tree.toList {α : Type} : Tree α → List α
  | .leaf => []
  | .node l v r => l.toList ++ [v] ++ r.toList

def Tree.depth : Tree α → Nat
  | .leaf => 0
  | .node l _ r => 1 + Nat.max l.depth r.depth

inductive Shape where
  | circle : Nat → Shape
  | rect (w : Nat) (h : Nat) : Shape
  | tri : Nat → Nat → Nat → Shape

def Shape.perim : Shape → Nat
  | .circle r => 6 * r
  | .rect w h => 2 * (w + h)
  | .tri a b c => a + b + c

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m+1, 0 => ack m 1
  | m+1, n+1 => ack m (ack (m+1) n)

def myLen {α : Type} (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | _ :: r => 1 + myLen r

def twice {β : Type} (f : β → β) (x : β) : β := f (f x)

def firstOr (d : α) : List α → α
  | [] => d
  | x :: _ => x

def main : IO Unit := do
  let t := [5, 3, 8, 1, 4, 7, 9].foldl Tree.insert .leaf
  IO.println s!"{t.size} {t.toList} {t.depth}"
  let e : Tree String := .leaf
  IO.println s!"{e.size} {(Tree.node .leaf "a" .leaf).toList}"
  let shapes : List Shape := [.circle 2, .rect 3 4, .tri 3 4 5]
  IO.println s!"{shapes.map Shape.perim}"
  IO.println s!"{fib 25} {ack 2 3} {myLen ["x", "y"]} {twice (· + 3) 10} {firstOr 0 [7, 8]} {firstOr "z" []}"
