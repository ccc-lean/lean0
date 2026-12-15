-- v3.5 UTF-8 字串：長度、take／drop、toList、map、比較、splitOn 在 C、IR（ruolean）與真 Lean 匯入三種後端都要一致
def s : String := "héllo 世界 🎉!"

def rev (xs : List Char) : List Char := xs.reverse

def countWide (cs : List Char) : Nat :=
  match cs with
  | [] => 0
  | c :: r => (if c.toNat > 127 then 1 else 0) + countWide r

def main : IO Unit := do
  IO.println s!"{s.length} {s.utf8ByteSize} {s.toList.length}"
  IO.println (s.drop 6)
  IO.println (s.take 7)
  IO.println (String.ofList (rev s.toList))
  IO.println s!"{countWide s.toList} {(s.toList.getD 7 'x')}"
  IO.println (s.map (fun c => if c == 'l' then 'L' else c))
  IO.println s!"{"世界" ++ "和平"} {"ä".push 'ö'} {String.singleton '界'}"
  IO.println s!"{decide ("b" < "é")} {decide ("世" < "界")} {"α,β,γ".splitOn ","}"
  IO.println s!"{(s.splitOn " ").length} {s.contains '界'}"
