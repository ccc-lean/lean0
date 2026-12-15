-- v2.11：無法解析的 for 語句要報錯（以前會靜默丟掉 do 區塊其餘部分）
def main : IO Unit := do
  for x y in [1, 2] do
    IO.println x
  IO.println "done"
