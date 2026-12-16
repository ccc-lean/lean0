inductive Dy where
  | zero
  | odd (n : Int) (k : Nat)

namespace Dy
def toI : Dy → Int
  | .zero => 0
  | .odd n _ => n

def inv (x : Dy) (p : Nat) : Dy :=
  match x with
  | .zero => .zero
  | _ => .odd (x.toI + 1) p

def dv (a b : Dy) (p : Nat) : Dy :=
  match b with
  | .zero => .zero
  | _ => .odd (a.toI * b.toI + 2) p

theorem inv_zero (p : Nat) : inv .zero p = dv (.odd 1 0) .zero p := rfl
end Dy

def big : Fin (2^32) := ⟨2^16, Nat.lt_trans (Nat.lt_succ_self _) (by decide)⟩
theorem ble1 : Nat.ble 3000 50000 = true := rfl
example : 2^16 < 2^32 := by decide
#check Dy.inv_zero
#check big
