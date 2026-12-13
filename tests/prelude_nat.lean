def main : Nat :=
  (if Nat.min 3 5 == 3 then 1 else 0)
  + (if Nat.max 3 5 == 5 then 2 else 0)
  + (if Nat.pow 2 10 == 1024 then 4 else 0)
  + (if Nat.gcd 12 18 == 6 then 8 else 0)
  + (if Nat.gcd 7 13 == 1 then 16 else 0)
