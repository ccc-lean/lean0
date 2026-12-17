-- v3.30：where／let rec 輔助函式、⁻¹、]'h、letI、BitVec 字面值、多樣式分支、字面值 match 的 rfl。
instance : Inv Nat := ⟨fun n => n + 1⟩
theorem i1 (a : Nat) : a⁻¹ = a + 1 := rfl
theorem i2 (a : Nat) : (a⁻¹)⁻¹ = a + 2 := rfl
def sh (n : Nat) : Nat := go n 0
where
  go : Nat → Nat → Nat
    | 0, acc => acc
    | k+1, acc => go k (acc + 1)
theorem w1 : sh 3 = 3 := by decide
def sh2 {α : Type} (xs : List α) (n : Nat) : Nat := loop xs
where
  loop : List α → Nat
    | [] => n
    | _ :: r => loop r + 1
theorem w2 : sh2 [1,2] 5 = 7 := by decide
def sr (xs : List Nat) : List Nat :=
  let rec loop : List Nat → List Nat → List Nat
    | acc, [] => acc
    | acc, x :: xs => loop (x :: acc) xs
  loop [] xs
theorem r1 : sr [1,2] = [2,1] := by decide
def t3 (xs : Array Nat) (i : Nat) (h : i < xs.size) : Nat := xs[i]'h
theorem t2 (n : Nat) : (letI k := n; k) = n := rfl
def f2 (n : Nat) : Nat := match n with | 0 => 0 | 1 => 5 | _ => 1
theorem a2 : f2 1 = 5 := rfl
theorem a4 : f2 7 = 1 := rfl
def isSmall : Nat → Bool
  | 0 | 1 | 2 => true
  | _ => false
theorem m1 : isSmall 1 = true := rfl
theorem m2 : isSmall 9 = false := rfl
def bv : BitVec 8 := 5#8
theorem b1 : (5#8).toNat = 5 := rfl
