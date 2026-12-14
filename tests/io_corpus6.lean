-- 字串處理
def isPal (s : String) : Bool :=
  let cs := s.toList.filter Char.isAlpha |>.map Char.toLower
  cs == cs.reverse

def caesar (k : Nat) (s : String) : String :=
  String.map (fun c => if c.isLower then Char.ofNat ((c.toNat - 97 + k) % 26 + 97) else c) s

def main : IO Unit := do
  IO.println (isPal "A man, a plan, a canal: Panama")
  IO.println (isPal "hello")
  IO.println (caesar 3 "hello, world")
  IO.println (", ".intercalate ["a", "b", "c"])
  IO.println ("abc".length + "hello".toUpper.length)
  IO.println ("a-b-c".replace "-" "+")
