partial def mkList (n : Nat) (acc : List Nat) : List Nat :=
  if n == 0 then acc else mkList (n - 1) (List.cons n acc)
def names (n : Nat) : List String := List.map (fun i => "item" ++ toString i) (mkList n List.nil)
