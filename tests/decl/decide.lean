-- v3.15：decide
theorem dec1 : 2 + 2 = 4 := by decide
theorem dec2 : (3 : Nat) < 5 := by decide
theorem dec3 : (true && false) = false := by decide
theorem dec4 : ¬ (1 = 2) := by decide
#check dec1
#check dec4
