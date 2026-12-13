def fb (n : Nat) : String :=
  if n % 15 == 0 then "FizzBuzz"
  else if n % 3 == 0 then "Fizz"
  else if n % 5 == 0 then "Buzz"
  else natToStr n

def main : IO Unit := do
  for i in [1:16] do
    IO.println (fb i)
