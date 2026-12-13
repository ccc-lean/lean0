def fact (n : Nat) : Nat := List.foldl (fun acc i => acc * (i + 1)) 1 (List.range n)

def fib (n : Nat) : Nat :=
  List.getD (List.foldl (fun st _ =>
    List.cons (List.getD st 1 0) (List.cons (List.getD st 0 0 + List.getD st 1 0) List.nil))
    (List.cons 0 (List.cons 1 List.nil)) (List.range n)) 0 0

def main : Nat :=
  (if Nat.pow 2 100 == 1267650600228229401496703205376 then 1 else 0)
  + (if fib 100 == 354224848179261915075 then 2 else 0)
  + (if fact 20 == 2432902008176640000 then 4 else 0)
  + (if fact 25 == 15511210043330985984000000 then 8 else 0)
  + (if Nat.pow 3 40 == 12157665459056928801 then 16 else 0)
  + (if 99999999999999999999 % 7 == 1 then 32 else 0)
  + (if 99999999999999999999 / 3 == 33333333333333333333 then 64 else 0)
  + (if 1000000000000000000 * 1000000000000000000 == 1000000000000000000000000000000000000 then 128 else 0)
