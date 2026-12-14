-- v2.3：do 區塊裡的語句層級 if（分支內重新賦值 mut、return），巢狀迴圈攜帶外層變數
def sumEven (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    if i % 2 == 0 then
      s := s + i
  return s

def nest (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    for j in [0:n] do
      s := s + i * j
  return s

def classify (n : Nat) : String := Id.run do
  let mut tag := "small"
  if n > 100 then
    tag := "big"
  else if n > 10 then
    tag := "medium"
  let mut k := 0
  for _ in [0:3] do
    k := k + 1
  return s!"{tag}{k}"

def firstOver (xs : List Nat) (t : Nat) : Nat := Id.run do
  for x in xs do
    if x > t then
      return x
  return 0

def countSplit (xs : Array Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := 0
  for x in xs do
    if x < 5 then
      lo := lo + 1
    else
      hi := hi + 1
  return lo * 100 + hi

def main : IO Unit := do
  IO.println s!"{sumEven 7} {nest 4}"
  IO.println s!"{classify 5} {classify 50} {classify 500}"
  IO.println s!"{firstOver [1, 4, 9, 2] 3} {firstOver [1, 2] 3}"
  IO.println s!"{countSplit #[1, 7, 3, 9, 4, 5]}"
  let mut total := 0
  for i in [0:5] do
    if i == 3 then
      IO.println "three"
    total := total + i
  if total > 5 then
    IO.println s!"total {total}"
  else
    IO.println "small"
