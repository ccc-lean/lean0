-- v3.25：kernel 的 Nat 加速運算（land、lor、xor、shiftLeft、shiftRight、gcd、log2）
theorem a1 : (12 &&& 10) = 8 := rfl
theorem a2 : (12 ||| 10) = 14 := rfl
theorem a3 : (12 ^^^ 10) = 6 := rfl
theorem a6 : Nat.gcd 1071 462 = 21 := rfl
theorem a7 : Nat.log2 1000000 = 19 := rfl
theorem a8 : (2 ^ 64 - 1) &&& 255 = 255 := by decide
theorem a4 : (1 <<< 40) = 1099511627776 := rfl
theorem a5 : (1099511627776 >>> 38) = 4 := rfl
