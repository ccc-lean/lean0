structure Pt where
  x : Float
  y : Float

structure Rec where
  id : Nat
  name : String
  tags : List String

inductive Wrap where
  | mk (n : Nat) (s : String)

structure Pair where
  fst : Nat
  snd : Nat

def origin : Pt := ⟨0, 0⟩
def mkRec (n : Nat) : Rec := ⟨n, s!"r{n}", ["a", "b"]⟩
def norm1 (p : Pt) : Float := p.x + p.y
def wrapLen (w : Wrap) : Nat :=
  match w with
  | Wrap.mk n s => n + s.length

def swap (p : Pair) : Pair := ⟨p.snd, p.fst⟩

def main : IO Unit := do
  let p : Pt := ⟨1.5, 2⟩
  IO.println s!"{norm1 p} {norm1 origin} {norm1 ⟨3, 4⟩}"
  let r := mkRec 7
  IO.println s!"{r.id} {r.name} {r.tags}"
  IO.println s!"{wrapLen ⟨3, "abc"⟩}"
  let q := swap ⟨1, 2⟩
  IO.println s!"{q.fst} {q.snd}"
