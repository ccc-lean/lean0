-- v3.5 @[extern] FFI 的 IR 版：C 實作在 examples/ffi/c/ffi.c（以 -DLEAN0_FFI_LEAN_H 編成 lean.h ABI），
-- tools/ir_test.sh 在 ruolean（--native）上執行，tools/import_test.sh 在真 Lean（--load-dynlib）上執行
@[extern "ffi_getenv_or"]
opaque getEnvOr : String → String → String

@[extern "ffi_str_rev"]
opaque strRev (s : String) : String

@[extern "ffi_checksum"]
opaque checksum : ByteArray → Nat

@[extern "ffi_is_even"]
opaque isEven : Nat → Bool

@[extern "ffi_square"]
def square (n : Nat) : Nat := n * n

def sumSq (xs : List Nat) : Nat := (xs.map square).foldl (· + ·) 0

def main : IO Unit := do
  IO.println (getEnvOr "LEAN0_FFI_SURELY_UNSET" "預設值")
  IO.println (strRev "lean0")
  IO.println (toString (checksum "abc".toUTF8))
  IO.println (toString ([1, 2, 3, 4].map isEven))
  IO.println (toString ((List.range 5).map square))
  IO.println (toString (sumSq [1, 2, 3]))
