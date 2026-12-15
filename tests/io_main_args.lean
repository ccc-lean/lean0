-- v2.10 使用者程式的 main 可以接命令列參數（測試時沒有參數）
def usage : String := "usage: prog <name>..."

def greet (names : List String) : List String :=
  names.map (fun n => "hello, " ++ n)

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.println usage
  for line in greet args do
    IO.println line
  IO.println s!"{args.length} args"
  return 0
