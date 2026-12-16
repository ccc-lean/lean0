-- v3.24：simp 化簡結構投影函式（reduceProjFn?）、simp [類別投影] 在 .instances 透明度展開 instance
open Std
theorem p1 (a b : Nat) : Rxc.HasSize.size a b = b + 1 - a := by simp [Rxc.HasSize.size]
theorem p2 (a b : Nat) : (a...=b).size = Rxc.HasSize.size a b := by simp [Rcc.size]
theorem p3 (a b : Nat) : (a...=b).size = b + 1 - a := by simp [Rcc.size, Rxc.HasSize.size]
structure Pt where
  x : Nat
  y : Nat
theorem p4 (a b : Nat) : (Pt.mk a b).x + (Pt.mk a b).y = a + b := by simp
theorem p5 (a b : Nat) (h : a = b) : (Pt.mk a 0).x = b := by simp [h]
#check fun (p : Pt) => p.x
