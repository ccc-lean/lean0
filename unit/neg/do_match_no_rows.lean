-- v2.11：語句層級 match 沒有分支要報錯
def main : IO Unit := do
  match 3 with
  IO.println "done"
