-- v3.15：使用者的 @[simp] 定理、:= rfl 的 defeq 標記、simp [f] 展開定義（f.eq_1）
def dbl (n : Nat) : Nat := n + n
@[simp] theorem dbl_zero : dbl 0 = 0 := rfl
theorem z1 : dbl 0 + 1 = 1 := by simp
@[simp] theorem dbl_eq (n : Nat) : dbl n = n + n := rfl
theorem z2 (a : Nat) : dbl a = a + a := by simp
theorem z3 (a : Nat) : dbl a + 0 = a + a := by simp [dbl]
namespace Foo
def sq (n : Nat) : Nat := n * n
def add3 {α : Type} (f : α → Nat) (x : α) : Nat := f x + 3
@[simp] theorem sq_zero : sq 0 = 0 := rfl
theorem b1 : sq 0 + 0 = 0 := by simp
theorem b2 (a : Nat) : sq a = a * a := by simp [sq]
theorem b3 (x : Nat) : add3 (fun y => y) x = x + 3 := by simp [add3]
@[simp] theorem sq_one : sq 1 = 1 := by simp [sq]
theorem b4 : sq 1 + sq 0 = 1 := by simp
end Foo
theorem b5 (a : Nat) : Foo.sq a + 0 = a * a := by simp [Foo.sq]
#check @Foo.add3
#check Foo.sq_one
