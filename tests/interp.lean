def s : String := s!"a{1 + 2}b"

def main : Nat := if s == "a3b" then 1 else 0
