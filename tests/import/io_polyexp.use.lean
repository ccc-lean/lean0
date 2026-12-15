import io_polyexp
#check @keepIf
#check @swapL
#check @myLen
#check @myId
#check @myMap
#check @applyN
#check @Tree.insertL
#check @firstOr
#eval myLen [1, 2, 3, 4]
#eval myLen ["a", "b"]
#eval myId "hello"
#eval myId (3.5 : Float)
#eval swapL [1] ["x", "y"]
#eval applyN (fun x => x * 2) 10 1
#eval myMap (fun x => x * 10) [1, 2, 3]
#eval myMap (fun (s : String) => s.length) ["ab", "cde"]
#eval myMap (fun (x : Nat) => decide (x > 1)) [1, 2, 3]
#eval keepIf (fun (x : Nat) => x % 2 == 0) [1, 2, 3, 4, 5, 6]
#eval keepIf (fun (c : Char) => c.isUpper) "aBcD".toList
#eval (((Tree.leaf : Tree Nat).insertL 1).insertL 2).toList
#eval (((Tree.leaf : Tree String).insertL "a").insertL "b").size
#eval firstOr ([] : List Float) 2.5
#eval firstOr [(1 : UInt64), 2] 9
def go (n : Nat) : Nat := myLen (List.replicate n 0) + applyN (· + 1) n 0
#eval go 5
