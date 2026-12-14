def classify (c : Char) : String :=
  match c with
  | 'a' => "A!"
  | '\n' => "newline"
  | 'é' => "e-acute"
  | _ => if c.isDigit then "digit" else if c.isAlpha then "alpha" else "other"

def main : IO Unit := do
  let c := 'x'
  IO.println s!"{c} {toString 'a'} {c.toNat} {Char.ofNat 66} {decide ('z' > 'a')} {c == 'x'}"
  IO.println s!"{classify 'a'} {classify '\n'} {classify 'é'} {classify '7'} {classify 'Q'} {classify '#'}"
  IO.println s!"{"hello".toList} {"abc".map Char.toUpper} {String.ofList ['h', 'i']} {String.ofList ['o', 'k']}"
  IO.println s!"{"Hello World".toUpper} {"ab1".any Char.isDigit} {"ab".all Char.isAlpha} {"xyz".contains 'y'}"
  IO.println s!"{"héllo".front} {"abc".back} {String.singleton 'q'} {"abc".push 'd'} {'é'.toNat} {'中'}"
  IO.println s!"{"a b  c".foldl (fun n ch => if ch == ' ' then n + 1 else n) 0} {'\''} {'\\'}"
