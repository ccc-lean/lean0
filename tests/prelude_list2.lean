def xs : List Nat := [1, 2, 3, 4, 5]
def e : List Nat := List.nil

def main : Nat :=
  (if List.length (List.filter (fun x => x % 2 == 1) xs) == 3 then 1 else 0)
  + (if List.length (List.take 2 xs) == 2 then 2 else 0)
  + (if List.headD (List.take 2 xs) 0 == 1 then 4 else 0)
  + (if List.length (List.drop 2 xs) == 3 then 8 else 0)
  + (if List.headD (List.drop 2 xs) 0 == 3 then 16 else 0)
  + (if List.foldr (fun a b => a - b) 0 xs == 1 then 32 else 0)
  + (if List.all xs (fun x => 0 < x) then 64 else 0)
  + (if List.any xs (fun x => x == 5) then 128 else 0)
  + (if List.isEmpty e then 256 else 0)
  + (if List.sum xs == 15 then 512 else 0)
  + (if List.isEmpty xs then 0 else 1024)
