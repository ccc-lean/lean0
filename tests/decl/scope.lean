universe u v
namespace Foo
def double (n : Nat) : Nat := n + n
#check double
#check double 2
theorem double_zero : double 0 = 0 := rfl
#check double_zero
namespace Bar
def quad (n : Nat) : Nat := double (double n)
#check quad
end Bar
#check Bar.quad
end Foo
#check Foo.double
open Foo
#check double 5
#check Bar.quad 1
section
variable {α : Type u} (xs : List α)
def len2 : Nat := xs.length + xs.length
#check @len2
theorem len2_eq : len2 xs = xs.length + xs.length := rfl
#check @len2_eq
variable {β : Sort v} [Inhabited α]
def pick (_b : β) : α := default
#check @pick
end
def mapPair {α : Type u} {β : Type v} (f : α → β) (p : α × α) : β × β := (f p.1, f p.2)
#check @mapPair
