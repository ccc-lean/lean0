def xs : List Nat := [1, 2, 3]
def ys : List Nat := [4, 5]

def first (l : List Nat) : Nat :=
  match l with
  | List.nil => 0
  | List.cons h _ => h

def main : Nat :=
  (if List.length xs == 3 then 1 else 0)
  + (if List.length (List.append xs ys) == 5 then 2 else 0)
  + (if List.length (List.map (fun x => x * 10) xs) == 3 then 4 else 0)
  + (if first (List.map (fun x => x * 10) xs) == 10 then 8 else 0)
  + (if List.foldl (fun a b => a + b) 0 xs == 6 then 16 else 0)
  + (if first (List.reverse xs) == 3 then 32 else 0)
