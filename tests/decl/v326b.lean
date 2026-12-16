def big1 : Nat := 18446744073709551616
def big2 : Nat := 1180591620717411303424
def big3 : Nat := 9223372036854775808
def notbig : Nat := 9223372036854775807
theorem bigEq : big1 * 64 = big2 := rfl
theorem usz : UInt64.size = 18446744073709551616 := rfl
#check (2 ^ 64 : Nat)
