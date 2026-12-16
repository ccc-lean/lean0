-- v3.21：有 index 的 inductive（輔助常數）、自反型別、三個以上建構子的線性 noConfusionType
inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n+1)

def Vec.map (f : α → β) : Vec α n → Vec β n
  | .nil => .nil
  | .cons a v => .cons (f a) (Vec.map f v)

inductive Ty where
  | nat | arr (a b : Ty)

inductive Tm : Ty → Type where
  | lit : Nat → Tm .nat
  | lam : (Nat → Tm b) → Tm (.arr a b)
  | app : Tm (.arr a b) → Tm a → Tm b

inductive Fin2 : Nat → Type where
  | fz : Fin2 (n+1)
  | fs : Fin2 n → Fin2 (n+1)

inductive Two : Nat → Bool → Type where
  | mk : (b : Bool) → Nat → Two n b
  | nx : Two n true → Two (n+1) false

inductive Vec2 (α : Type u) : Nat → Type u where
  | nil : Vec2 α 0
  | cons : α → (n : Nat) → Vec2 α n → Vec2 α (n+1)

inductive W where
  | leaf | node (f : Nat → W)

inductive T3 where
  | a (n : Nat) | b | c (x : Bool)

inductive T4 (α : Type) where
  | a (n : α) | b | c (x : Bool) (y : T4 α)

#check @Vec.map
#check @Vec.cons.inj
#check @Vec.cons.injEq
#check @Tm.app.inj
#check @Tm.brecOn.eq
#check @Two.brecOn.eq
#check @W.below
#check @T3.noConfusionType
#check @Vec2.cons.noConfusion
