import Sys

def main : IO Unit := do
  IO.println (toString (square 12))
  IO.println (strRev "abc" ++ "|" ++ toString (isEven 7))
