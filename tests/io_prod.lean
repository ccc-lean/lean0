-- v2.6：帶型別參數的 structure、Prod / (a, b) / α × β / p.1 p.2、樣式與 let 解構、投影函式當值
structure Pair (α : Type) (β : Type) where
  fst : α
  snd : β

structure Box (α : Type) where
  val : α
  tag : String

def swapP (p : Pair α β) : Pair β α := ⟨p.snd, p.fst⟩
def mkBox (x : α) : Box α := { val := x, tag := "b" }
def getv (b : Box Nat) : Nat := b.val + 1

def divmod (a b : Nat) : Nat × Nat := (a / b, a % b)

def sumP : Nat × Nat → Nat
  | (a, b) => a + b

def zipL : List α → List β → List (α × β)
  | x :: xs, y :: ys => (x, y) :: zipL xs ys
  | _, _ => []

def lookup (k : String) : List (String × Nat) → Option Nat
  | [] => none
  | (k2, v) :: rest => if k == k2 then some v else lookup k rest

def main : IO Unit := do
  let p : Pair Nat String := ⟨1, "a"⟩
  let q := swapP p
  IO.println s!"{q.fst} {q.snd}"
  let b := mkBox 41
  IO.println s!"{getv b} {b.tag} {(mkBox "s").val}"
  let c : Box String := { val := "x", tag := "t" }
  let d := { c with val := "y" }
  IO.println s!"{c.val} {d.val} {d.tag} {[mkBox 1, mkBox 2].map Box.val}"
  let r := divmod 17 5
  IO.println s!"{r.fst} {r.snd} {sumP r} {r} {r.1 * 5 + r.2}"
  let t : Nat × String × Bool := (1, "a", true)
  IO.println s!"{t} {t.2.1} {t.snd.snd}"
  let xs := zipL [1, 2, 3] ["x", "y"]
  IO.println s!"{xs} {xs.map Prod.fst} {xs.map Prod.snd} {(3, 4) == (3, 4)} {(3, 5) == (3, 4)}"
  let (u, v) := r
  IO.println s!"{u + v} {((5, 6) : Nat × Nat).2}"
  match lookup "b" [("a", 1), ("b", 2)] with
  | some n => IO.println s!"found {n}"
  | none => IO.println "none"
  let mut acc := (0, 1)
  for _ in [0:10] do
    acc := (acc.2, acc.1 + acc.2)
  IO.println s!"{acc}"
