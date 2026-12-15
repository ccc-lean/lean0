universe u v

-- structure … extends：父結構成為子物件欄位 toP
structure P where
  x : Nat
  y : Nat

structure Q extends P where
  z : Nat

def q1 : Q := { x := 1, y := 2, z := 3 }
def f (q : Q) : Nat := q.x + q.z

-- class 的父結構：投影是 instance
class C1 (α : Type u) where
  op : α → α
class C2 (α : Type u) extends C1 α where
  e : α
instance : C2 Nat where
  op := fun x => x + 1
  e := 0
def g (n : Nat) [C2 Nat] : Nat := C1.op n

-- 預設值、覆寫父結構的預設值、繼承的預設值
structure Cfg where
  a : Nat := 3
  b : Bool := true
  c : Nat

structure Cfg2 extends Cfg where
  d : String := "x"
  a := 7

def k1 : Cfg := { c := 1 }
def k2 : Cfg2 := { c := 2 }
def k3 (k : Cfg2) : Cfg2 := { k with a := 5, d := "y" }
def k4 (k : Cfg2) : Nat := k.a + k.c

-- 匯入的父 class（Functor 的 mapConst 有預設值）
class Mo (m : Type u → Type v) extends Functor m, Pure m where
  bnd : {α β : Type u} → m α → (α → m β) → m β

instance : Mo Option where
  map := Option.map
  pure := some
  bnd := Option.bind

structure Tri extends Cfg, Inhabited Nat where
  e : Nat

#check @Q.mk
#check @Q.mk._flat_ctor
#check @C2.toC1
#check k2
#check @Mo.mapConst._inherited_default
#check @Tri.mk
