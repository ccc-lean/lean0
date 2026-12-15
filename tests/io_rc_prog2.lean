inductive Expr where
  | num (n : Int)
  | add (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
deriving Repr

def Expr.eval : Expr → Int
  | .num n => n
  | .add a b => a.eval + b.eval
  | .mul a b => a.eval * b.eval
  | .neg a => - a.eval

def Expr.show : Expr → String
  | .num n => toString n
  | .add a b => s!"({a.show} + {b.show})"
  | .mul a b => s!"({a.show} * {b.show})"
  | .neg a => s!"-{a.show}"

structure Stack (α : Type) where
  items : List α := []

def Stack.push {α : Type} (s : Stack α) (x : α) : Stack α := { s with items := x :: s.items }
def Stack.pop? {α : Type} (s : Stack α) : Option (α × Stack α) :=
  match s.items with
  | [] => none
  | x :: rest => some (x, { s with items := rest })

def rpn (toks : List String) : Option Int := Id.run do
  let mut st : List Int := []
  for t in toks do
    match t with
    | "+" => match st with
      | b :: a :: r => st := (a + b) :: r
      | _ => return none
    | "*" => match st with
      | b :: a :: r => st := (a * b) :: r
      | _ => return none
    | s => match s.toInt? with
      | some n => st := n :: st
      | none => return none
  match st with
  | [x] => return some x
  | _ => return none

def fizz (n : Nat) : String :=
  if n % 15 == 0 then "FizzBuzz"
  else if n % 3 == 0 then "Fizz"
  else if n % 5 == 0 then "Buzz"
  else toString n

def countChars (s : String) : Nat := s.toList.filter (·.isAlpha) |>.length

def main : IO Unit := do
  let e := Expr.add (.num 2) (.mul (.num 3) (.neg (.num 4)))
  IO.println s!"{e.show} = {e.eval}"
  let s := (Stack.mk []).push 1 |>.push 2
  match s.pop? with
  | some (x, s') => IO.println s!"popped {x}, left {s'.items}"
  | none => IO.println "empty"
  IO.println (rpn ["3", "4", "+", "2", "*"])
  IO.println (rpn ["3", "+"])
  IO.println ((List.range 16).drop 1 |>.map fizz |> String.intercalate " ")
  IO.println (countChars "a1b2 c3!")
  let nums := [3, 1, 4, 1, 5, 9, 2, 6]
  IO.println s!"sum={nums.foldl (· + ·) 0} max={nums.foldl max 0} sorted={nums.mergeSort}"
  IO.println (nums.zip (List.range nums.length) |>.filter (fun (v, i) => v > i))
  let rec go (n : Nat) (acc : List Nat) : List Nat := match n with
    | 0 => acc
    | k + 1 => go k (k :: acc)
  IO.println (go 5 [])
  IO.println ("abc".push 'd' |>.length)
  IO.println ('a'.toNat, Char.ofNat 66)
  IO.println (String.ofList ['x', 'y'])
  IO.println ("a,b,,c".splitOn ",")
  IO.println ([1,2,3].any (· > 2), [1,2,3].all (· > 2))
