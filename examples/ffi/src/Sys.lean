-- v2.7 @[extern] FFI 範例：這些宣告的實作在 c/ffi.c
@[extern "ffi_getenv_or"]
opaque getEnvOr : String → String → String

@[extern "ffi_str_rev"]
opaque strRev (s : String) : String

@[extern "ffi_checksum"]
opaque checksum : ByteArray → Nat

@[extern "ffi_is_even"]
opaque isEven : Nat → Bool

@[extern "ffi_say"]
opaque say : String → IO Unit

-- 有本體的 def 也可以綁定 C（lean0 用 C 實作；真 Lean 編譯時同樣走 extern）
@[extern "ffi_square"]
def square (n : Nat) : Nat := n * n
