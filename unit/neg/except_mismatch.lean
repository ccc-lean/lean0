-- Except 的錯誤型別不一致要報錯
def g (n : Nat) : Except String Nat := if n == 0 then throw 5 else pure n
def main : IO Unit := IO.println (match g 1 with | .ok v => v | .error _ => 0)
