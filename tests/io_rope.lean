-- v2.8：長字串串接（字串繩）後的長度、比較、取子字串與雜湊行為要與一般字串相同
partial def build (i : Nat) (acc : String) : String :=
  if i == 0 then acc else build (i - 1) (acc ++ toString i ++ ",")

partial def buildR (i : Nat) (acc : String) : String :=
  if i == 0 then acc else buildR (i - 1) (toString i ++ "," ++ acc)

def main : IO Unit := do
  let a := build 300 ""
  let b := buildR 300 ""
  IO.println a.length
  IO.println b.length
  IO.println (a == b)
  IO.println ((a ++ b).length)
  IO.println (String.join [a, b, a]).length
  let c := a ++ "|" ++ a
  IO.println (c == a ++ "|" ++ a)
  IO.println (c.take 20)
  IO.println (c.drop (c.length - 12))
  IO.println (a.startsWith "300,299,")
  IO.println (b.startsWith "1,2,3,")
  IO.println ((a.splitOn ",").length)
