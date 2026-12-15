class Foo (α : Type) where
  foo : α → Nat
  bar : Nat

instance : Foo Nat where
  foo x := x + 1
  bar := 3

instance instFooBool : Foo Bool := ⟨fun b => if b then 1 else 0, 2⟩

instance {α : Type} [Foo α] : Foo (List α) := { foo := fun xs => xs.length, bar := 0 }

def useFoo (n : Nat) : Nat := Foo.foo n + Foo.bar Nat

class Sz (α : Type) where
  sz : α → Nat

namespace Sz
instance natSz : Sz Nat := ⟨fun n => n⟩
end Sz

instance {α : Type} [Sz α] : Sz (List α) where
  sz xs := xs.foldl (fun acc x => acc + Sz.sz x) 0

instance {α β : Type} [Sz α] [Sz β] : Sz (α × β) := ⟨fun p => Sz.sz p.1 + Sz.sz p.2⟩

def total (xs : List Nat) : Nat := Sz.sz xs
structure V where
  x : Nat
  y : Nat

instance : Inhabited V := ⟨⟨0, 0⟩⟩
instance : ToString V where
  toString p := toString p.x ++ "," ++ toString p.y
instance : Add V := ⟨fun a b => ⟨a.x + b.x, a.y + b.y⟩⟩
instance (priority := 50) : OfNat V 0 := ⟨⟨0, 0⟩⟩
instance : ToString Bool := ⟨fun b => if b then "T" else "F"⟩
def addV (a b : V) : V := a + b
def showV (p : V) : String := toString p
#check @Foo.bar
#check @Foo.foo
#check useFoo
#check @instSzProd
#check (0 : V)
#check total
