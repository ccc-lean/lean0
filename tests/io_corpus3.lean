-- 二元樹、遞迴、deriving Repr
inductive Tree where
  | leaf : Tree
  | node : Tree → Nat → Tree → Tree

namespace Tree
def insert : Tree → Nat → Tree
  | leaf, v => node leaf v leaf
  | node l x r, v => if v < x then node (l.insert v) x r else if v > x then node l x (r.insert v) else node l x r

def toList : Tree → List Nat
  | leaf => []
  | node l x r => l.toList ++ [x] ++ r.toList

def depth : Tree → Nat
  | leaf => 0
  | node l _ r => 1 + max l.depth r.depth
end Tree

def main : IO Unit := do
  let t := [5, 3, 8, 1, 4, 7, 9, 3].foldl Tree.insert Tree.leaf
  IO.println t.toList
  IO.println t.depth
