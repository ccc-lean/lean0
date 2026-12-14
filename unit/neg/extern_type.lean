@[extern "my_inc"]
opaque inc : Nat → Nat

def main : IO Unit := IO.println (inc "x")
