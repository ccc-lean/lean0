/- 外層註解 /- 內層註解 -/ 仍然是註解 -/

def hexVal : Nat := 0x10 + 0b101 + 0o17 + 1_000

def escOk : Nat := if "a\tb\r" == "a\tb\r" then 1 else 0

def cmp : Nat := if 5 ≤ 6 ∧ 3 ≠ 4 then 1 else 0

def inc : Nat → Nat := λ x => x + 1

def lamVal : Nat := inc 4

def unicodeOps : Nat :=
  (if 5 ≤ 6 then 10 else 0)
  + (if 7 ≥ 8 then 100 else 0)
  + (if 3 ≠ 4 then 1 else 0)
  + (if true ∧ false then 100 else 0)
  + (if true ∨ false then 2 else 0)
  + (if ¬ false then 4 else 0)

def main : Nat := hexVal + escOk + cmp + lamVal + unicodeOps
