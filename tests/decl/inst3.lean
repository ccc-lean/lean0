class C1 (m : Type → Type) [inst : Functor m] where
  imp : m Nat → Nat
class C2 (n : Nat) [NeZero n] [Inhabited Nat] where
  imp : Nat
structure S2 (m : Type → Type) [inst : Functor m] where
  imp : m Nat → Nat
def d1 (n : Nat) [NeZero n] : Nat := n
class Rt (m : Type → Type) where
  CR : m α → α → Prop
def Ident (α : Type) := α
instance : Functor Ident where
  map f x := f x
instance : Rt Ident where
  CR x a := x = a
class LRt (m : Type → Type) [inst : Functor m] [inst_1 : Rt m] where
  imp {α : Type} {P : α → Prop} {x : m (Subtype P)} {a : α} : Rt.CR (Subtype.val <$> x) a → P a
theorem t2 (a b : Nat) (h : a = b) (q : b > 0) : a > 0 := by
  subst h
  exact q
def i1 (x : Ident (Nat × Nat)) : Nat := x.1
#check @Rt.CR
#check @LRt.mk
structure SP where
  h : 1 = 1
class CP (n : Nat) where
  h : n = n
#check SP
#check CP
