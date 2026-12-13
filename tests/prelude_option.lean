def o : Option Nat := Option.some 7
def n : Option Nat := Option.none

def main : Nat :=
  (if Option.isSome o then 1 else 0)
  + (if Option.isNone o then 2 else 0)
  + (if Option.isNone n then 4 else 0)
  + (if Option.getD o 0 == 7 then 8 else 0)
  + (if Option.getD n 9 == 9 then 16 else 0)
  + (if Option.isSome (Option.map (fun x => x + 1) o) then 32 else 0)
