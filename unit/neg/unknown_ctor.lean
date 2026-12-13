inductive T where
  | a
  | b
def m (t : T) : Nat := match t with
  | T.a => 1
  | T.c => 2
def main : Nat := m T.a
