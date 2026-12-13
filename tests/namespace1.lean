namespace Foo
def bar : Nat := 7
def baz : Nat := bar + 1
inductive T where
  | mk (v : Nat)
def T.f (t : T) : Nat :=
  match t with
  | T.mk v => v
def useT (x : T) : Nat := T.f x
end Foo

def main : Nat := Foo.baz + Foo.useT (Foo.T.mk 10)
