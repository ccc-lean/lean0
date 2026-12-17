-- v3.29：xs[i] 的索引證明在 assumption 找不到時用 omega（get_elem_tactic）。
def g1 (xs : Array Nat) (i : Nat) (h : i + 1 < xs.size) : Nat := xs[i]
def g2 (xs : Array Nat) (i j : Nat) (h : i < j) (h2 : j ≤ xs.size) : Nat := xs[i]
