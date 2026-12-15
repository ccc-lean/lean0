-- v2.10 let rec：區域遞迴函式（可用外層參數）
def sumTo (n : Nat) : Nat :=
  let rec go (k acc : Nat) : Nat :=
    match k with
    | 0 => acc
    | k + 1 => go k (acc + k + 1)
  go n 0

def countBig (xs : List Nat) (m : Nat) : Nat :=
  let rec loop (ys : List Nat) (c : Nat) : Nat :=
    match ys with
    | [] => c
    | y :: r => if y > m then loop r (c + 1) else loop r c
  loop xs 0

def fib (n : Nat) : Nat :=
  let rec step (i a b : Nat) : Nat :=
    match i with
    | 0 => a
    | i + 1 => step i b (a + b)
  step n 0 1

partial def collatz (n : Nat) : Nat :=
  let rec go (x steps : Nat) : Nat :=
    if x ≤ 1 then steps
    else if x % 2 == 0 then go (x / 2) (steps + 1)
    else go (3 * x + 1) (steps + 1)
  go n 0

def render (xs : List String) (sep : String) : String :=
  let rec join (ys : List String) : String :=
    match ys with
    | [] => ""
    | [y] => y
    | y :: r => y ++ sep ++ join r
  "[" ++ join xs ++ "]"

def main : IO Unit := do
  IO.println (toString (sumTo 100))
  IO.println (toString (countBig [1, 5, 9, 12, 3] 4))
  IO.println (toString (fib 30))
  IO.println (toString (collatz 27))
  IO.println (render ["a", "b", "c"] ", ")
  IO.println (toString ((sumTo 3) + 1))
