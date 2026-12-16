-- v3.22：match 的更多部分照 Lean 產生：nomatch／contradiction、Decidable 模式、巢狀 match 的欄位、
-- matcher 編號、自動 generalize、值 pattern、自動綁定的型別
def fin0 (i : Fin 0) : Nat := nomatch i
theorem ltBad (h : 2 < 1) : False := nomatch h
theorem c1 (h : False) : 1 = 2 := by contradiction
theorem c2 (h : ¬ (1 = 1)) : False := by contradiction
def dsel (p : Prop) [inst : Decidable p] : Bool :=
  match inst with
  | .isTrue _ => true
  | .isFalse _ => false
def od (a b : Option Nat) : Bool :=
  match a with
  | none => match b with
    | none => true
    | some _ => false
  | some _ => false
def k2 (b : Bool) (c : List Nat) : Nat :=
  (match b with
    | true => 1
    | false => 2) + (match c with
    | [] => 3
    | _ :: _ => 4)
inductive E where
  | a | b (n : Nat) | c (x y : E)
def m1 (e : E) (l : List Bool) : Nat :=
  match l with
  | [] => 0
  | _ :: _ => match e with
    | .a => 1
    | .b n => n
    | _ => 3
theorem gen (b : Bool) (h : (match b with | true => 1 | false => 2) = 1) : True :=
  match b with
  | true => trivial
  | false => trivial
def vs (s : String) : Nat :=
  match s with
  | "x" => 1
  | "y" => 2
  | _ => 3
def vc (c : Char) : Nat :=
  match c with
  | 'a' => 1
  | _ => 2
def vu (u : UInt8) : Nat :=
  match u with
  | 0 => 1
  | 7 => 2
  | _ => 3
theorem ab1 : Option.getD none a = a := rfl
theorem ab2 (h : a = b) : b = a := h.symm
def gt {α : Type} : (o : Option α) → o.isSome → α
  | some x, _ => x
theorem sg : ∀ (x : Option Nat), x = x
| some _ => rfl
| none => rfl
def olt (r : α → β → Prop) : Option α → Option β → Prop
  | none,   some _ => True
  | some x, some y => r x y
  | _,      _      => False
instance instDecOlt (r : α → β → Prop) [s : DecidableRel r] : DecidableRel (olt r)
  | none,   some _ => isTrue  trivial
  | some x, some y => s x y
  | some _, none   => isFalse not_false
  | none,   none   => isFalse not_false
def orE (a b : Option Nat) : Option Nat := a <|> b
#check fin0
#check ltBad
#check c1
#check dsel.match_1
#check od.match_1
#check k2.match_1
#check k2.match_3
#check m1.match_1
#check m1.match_4
#check m1._sparseCasesOn_1
#check gen.match_1_1
#check vs.match_1
#check vc.match_1
#check vu.match_1
#check @ab1
#check @ab2
#check @gt
#check sg
#check @instDecOlt
#check orE
