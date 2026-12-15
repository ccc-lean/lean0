import io_univ
set_option pp.universes true
#check @uLen
#check @uId
#check @uApply
#check @uMap
#check @uOr
#check @uFixed
#check @uHead
#eval uLen [[1], [2, 3]]
#eval uLen [Nat, Bool, String]
#eval uId (5 : Nat)
#eval uApply (fun (s : String) => s.length) "abcd"
#eval uMap ["a", "bc"] (fun s => s ++ "!")
#eval uOr (some [1]) "y"
#eval uHead ["p", "q"]
#eval uHead ([] : List Nat)
