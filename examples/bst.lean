inductive Tree where
  | leaf
  | node (v : Nat) (l : Tree) (r : Tree)

def insert (t : Tree) (x : Nat) : Tree :=
  match t with
  | Tree.leaf => Tree.node x Tree.leaf Tree.leaf
  | Tree.node v l r => if x < v then Tree.node v (insert l x) r else Tree.node v l (insert r x)

def depth (t : Tree) : Nat :=
  match t with
  | Tree.leaf => 0
  | Tree.node _ l r => 1 + Nat.max (depth l) (depth r)

def main : Nat :=
  depth (List.foldl (fun t x => insert t x) Tree.leaf [5, 3, 8, 1, 4, 9])
