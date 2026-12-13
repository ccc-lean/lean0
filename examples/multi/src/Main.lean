import List2
import Util
import Lib

def main : IO Unit := do
  IO.println s!"sum = {sumDoubled [1, 2, 3]}!"
  IO.println (toString (double 21))
  IO.println (toString (triple 7))
