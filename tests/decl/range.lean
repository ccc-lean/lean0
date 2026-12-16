-- v3.24：多型範圍記法（Init.Data.Range.Polymorphic.PRange 的 syntax 與 macro_rules）
open Std
#check (1...=5 : Rcc Nat)
#check (2...<5 : Rco Nat)
#check (2<...=5 : Roc Nat)
#check (2<...<5 : Roo Nat)
#check (2<...5 : Roo Nat)
#check (2...* : Rci Nat)
#check (2<...* : Roi Nat)
#check (*...=5 : Ric Nat)
#check (*...<5 : Rio Nat)
#check (*...5 : Rio Nat)
#check (*...* : Rii Nat)
#check fun (a b : Nat) => (a + 1...=b * 2).size
#check fun (a b : Nat) => (a...=b).toList
def r1 : Rcc Nat := 1...=5
def r2 (a b : Nat) : Roo Nat := a + 1<...<b * 2
def r3 (b : Nat) : List (Ric Nat) := [*...=b, *...=b + 1]
def r4 (a : Nat) : Rci Nat := a...*
