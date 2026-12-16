-- v3.21：依值 match（rfl 精煉、injection、index 子項精煉）、nomatch／nofun
set_option linter.defProp false
def eqSymm3 {α : Type} {a b : α} (h : a = b) : b = a := match h with
  | rfl => rfl
theorem eqS4 {α : Type} (a b : α) (h : a = b) : b = a := match h with
  | rfl => rfl
def f1 {a b : Nat} (h : a = b) : Nat := match h with
  | rfl => 0
def f3 (a b : Nat) (h : a = b) : Nat := match h with
  | rfl => 0
def g1 {α β : Type} (h : α = β) : Nat := match h with
  | Eq.refl _ => 0
def castTo9 {α β : Type} (h : α = β) (x : α) : β := match h with
  | rfl => x
def n1 (h : False) : Nat := nomatch h
inductive Em : Type
def n4 (e : Em) : Nat := nomatch e
theorem t1 (h : False) : 1 = 2 := nomatch h
def t2 : Empty → Nat := nofun
theorem t3 (a : Nat) (h : False) : a = a + 1 := nomatch h
def t4 (_x : Nat) (e : Empty) : Nat := nomatch e
#check @eqSymm3
#check @f3
#check @castTo9
#check @n4
#check @t2
#check @t3
inductive Ty2 where
  | nat | arr (a b : Ty2)
inductive Tm2 : Ty2 → Type where
  | lit : Nat → Tm2 .nat
  | lam : (Nat → Tm2 b) → Tm2 (.arr a b)
  | app : Tm2 (.arr a b) → Tm2 a → Tm2 b
def gg : Tm2 (.arr a b) → Nat
  | .lam _ => 0
  | .app _ _ => 1
inductive P2 : List Nat → Type where
  | a : P2 [1, 2]
  | b (x : Nat) : P2 [x]
def hh : P2 [3] → Nat
  | .b x => x
inductive Q2 : Option (Nat × Bool) → Type where
  | n : Q2 none
  | s (p : Nat × Bool) : Q2 (some p)
def qq : Q2 (some (1, true)) → Nat × Bool
  | .s p => p
#check @gg
#check @hh
#check @qq
