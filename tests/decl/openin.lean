-- v3.24：open A B 依序解析（B 可以在 A 底下）、open … in 只對下一個指令有效
open Nat in theorem x1 (n : Nat) : succ n = n + 1 := rfl
#check x1
open String.Slice Pattern in
theorem t1 {ρ : Type} {pat : ρ} [ForwardPattern pat] {s : String.Slice} :
    s.skipPrefix? pat = ForwardPattern.skipPrefix? pat s := (rfl)
#check t1
open String.Slice.Pattern in
#check (1 : Nat)
#check @String.Slice.Pattern.ForwardPattern.skipPrefix?
