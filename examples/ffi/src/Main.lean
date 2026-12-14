import Sys

def main : IO Unit := do
  say "hello from C"
  IO.println (getEnvOr "LEAN0_FFI_SURELY_UNSET" "預設值")
  IO.println (strRev "lean0")
  IO.println (toString (checksum "abc".toUTF8))
  IO.println (toString ([1, 2, 3, 4].map isEven))
  IO.println (toString ((List.range 5).map square))
