-- v3.20：依值 match（index 是 n+1 的 Vec 只剩 cons 一種情況；cons 的隱式 n 成為 pattern 變數）
inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n+1)

def Vec.head : Vec α (n+1) → α
  | .cons a _ => a

def Vec.tail : Vec α (n+1) → Vec α n
  | .cons _ v => v

def Vec.map (f : α → β) : Vec α n → Vec β n
  | .nil => .nil
  | .cons a v => .cons (f a) (Vec.map f v)

#check @Vec.head
#check @Vec.head.match_1
#check @Vec.tail
#check @Vec.map
#check @Vec.map.match_1
-- v3.27：match h : e with（分支裡 h : e = p）
def mh1 (x : Nat) : Nat :=
  match _h : x == 0 with
  | true => 0
  | false => 1
theorem mh2 (b : Bool) : True :=
  match h : b with
  | true => (fun (_ : b = true) => trivial) h
  | false => trivial
def mh3 [BEq α] [LawfulBEq α] : DecidableEq α := fun x y =>
  match h : x == y with
  | false => isFalse (not_eq_of_beq_eq_false h)
  | true => isTrue (eq_of_beq h)
-- rfl pattern 決定建構子裡的 _
theorem se1 {p : α → Prop} : ∀ {a1 a2 : {x // p x}}, Subtype.val a1 = Subtype.val a2 → a1 = a2
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
theorem se2 {p : α → Prop} : ∀ {a1 a2 : {x // p x}}, a1.val = a2.val → a1 = a2
  | ⟨_, _⟩, ⟨_, _⟩, h => by cases h; rfl
#check @se1
#check @se2
#check mh1
#check mh2
#check @mh3
