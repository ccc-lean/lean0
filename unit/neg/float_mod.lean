def f (x : Float) : Float := x % 2.0
def main : IO Unit := IO.println (toString (f 3.0))
