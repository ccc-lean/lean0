-- v3.27：型別位置帶期待型別 Sort ?u 再 elaborate（elabAsElim 的 b.casesOn P Q）
abbrev nCTE {α : Sort u} (f : α → Nat) (P : Sort w) (x y : α) : Sort w :=
  ((f x).beq (f y)).casesOn P (P → P)

/-- Auxiliary definition for generating compact `noConfusion` for enumeration types -/
abbrev nCE {α : Sort u} (f : α → Nat) {P : Sort w} {x y : α} (h : x = y) : nCTE f P x y :=
  ((f x).beq (f y)).casesOn
    (motive := fun b => (f x).beq (f y) = b → b.casesOn P (P → P))
    (fun h' => False.elim (Nat.ne_of_beq_eq_false h' (congrArg f h)))
    (fun _ a => a)
    rfl
#check @nCE
