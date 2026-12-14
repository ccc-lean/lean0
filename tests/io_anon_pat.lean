structure Pt where
  x : Nat
  y : Nat

inductive Wrap where
  | mk (n : Nat) (s : String)

def sumPt (p : Pt) : Nat :=
  match p with
  | ⟨a, b⟩ => a + b

def wl (w : Wrap) : Nat :=
  match w with
  | ⟨n, s⟩ => n * s.length

def firstX (ps : List Pt) : Nat :=
  match ps with
  | ⟨a, _⟩ :: _ => a
  | [] => 0

def main : IO Unit := do
  IO.println s!"{sumPt ⟨3, 4⟩} {wl ⟨2, "abc"⟩} {firstX [⟨9, 1⟩]} {firstX []}"
  let ⟨a, b⟩ := (⟨5, 6⟩ : Pt)
  IO.println s!"{a} {b}"
  let p : Pt := ⟨7, 8⟩
  let r := (let ⟨u, v⟩ := p; u * v)
  IO.println s!"{r}"
