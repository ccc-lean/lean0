-- v3.24：defeq 的結構 eta（isDefEqEtaStruct）、.rec 一律照 elabAsElim 從期待型別推 motive
universe u
theorem r1 {α : Type} {a b : α} (p : α → Prop) (h : a = b) (ha : p a) : p b := h.rec ha
theorem r2 {α : Type} {a b : α} (p : α → Prop) (h : a = b) (ha : p a) : p b := Eq.rec ha h
theorem r3 {α β : Sort u} {a : α} {b : β} (h : HEq a b) : α = β := h.rec (Eq.refl α)
theorem r4 {α : Sort u} {a b : α} (h : a = b) : b = a := h.rec rfl
theorem e1 {α β : Type} (p : α × β) : (p.fst, p.snd) = p := rfl
theorem e2 {α β : Type} (p : α × β) : p = (p.fst, p.snd) := rfl
theorem e3 {α β : Type} (p : α × β) : Prod.mk p.fst p.snd = p := rfl
theorem e4 (p : Nat × Nat) : (p.fst, p.snd) = p := rfl
example (p : Nat × Nat) : p = (p.fst, p.snd) := Eq.refl p
#check fun (p : Nat × Nat) => (rfl : (p.1, p.2) = p)
