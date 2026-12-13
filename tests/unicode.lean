def αβ (α : Nat) : Nat := α + 1

def γδ (x : Nat) : Nat := let δ := x * 2; δ + 1

def main : Nat := αβ 4 + γδ 3
