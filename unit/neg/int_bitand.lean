def f (a : Int) : Int := a &&& 1
def main : IO Unit := IO.println (toString (f 3))
