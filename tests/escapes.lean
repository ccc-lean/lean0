def a : String := "\x41\u0042"
def b : String := "\u03B1"

def main : Nat :=
  (if a == "AB" then 1 else 0) + (if b == "α" then 10 else 0)
