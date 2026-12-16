theorem t1 (a b : Nat) : a + b = b + a := by simp only [Nat.add_comm a b]
theorem t2 {α} {xs : Array α} {i : Nat} : xs.zipIdx i = xs.zip (Array.range' i xs.size) := by
  simp only [Array.zip_of_prod (Array.zipIdx_map_fst _ _) (Array.zipIdx_map_snd _ _)]
theorem t3 (a b : Nat) (h : b = a) : a + 0 = b := by simp [h.symm]
#check @t1
