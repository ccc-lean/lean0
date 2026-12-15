#!/bin/bash
# v3.1 Lean IR 後端測試（需要 ruolean；沒有就跳過）：
#   1. 每個黃金測試用 `LEAN0_OPTS=--olean-ir=模組名` 編成 .olean（內含 Lean.IR.declMapExt 的 IR 宣告），
#      交給 ruolean 執行，輸出必須與 tests/expected 相同。
#   2. SELF=1 時：把 lean0 自己編成 IR，在 ruolean 上編譯 lean0.lean，產生的 C 必須與原生 lean0 逐位元相同；
#      再用 ruolean 上的 lean0 把自己與幾個黃金測試編成 IR .olean（-o 檔案），也必須與原生 lean0 逐位元相同（v3.2）。
# 環境變數：RUOLEAN=ruolean 執行檔、LEAN_LIB=Lean 4.36 的 lib/lean（ruolean 要讀 Init 等 .olean）。
# 注意：ruolean 要用 `LEAN_INCLUDE=<lean>/include cargo build --release` 建置，才會有 lean.h 的內嵌函式。
set -u
cd "$(dirname "$0")/.."
# macOS 沒有 timeout（coreutils 裝的是 gtimeout）；兩個都沒有就不限時直接執行
if ! command -v timeout > /dev/null 2>&1; then
  if command -v gtimeout > /dev/null 2>&1; then timeout() { gtimeout "$@"; }
  else timeout() { shift; "$@"; }; fi
fi
L0=${L0:-build/stage2}
R=${RUOLEAN:-}
if [ -z "$R" ] || [ ! -x "$R" ] || [ -z "${LEAN_LIB:-}" ]; then
  echo "  ir：沒有設定 RUOLEAN 與 LEAN_LIB，跳過"; exit 0
fi
export LEAN_LIB
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
pass=0; fail=0
for f in tests/*.lean; do
  b=$(basename "$f" .lean); exp=tests/expected/$b.out
  [ -f "$exp" ] || continue
  m=T_${b//[^A-Za-z0-9]/_}
  LEAN0_OPTS=--olean-ir=$m "$L0" "$f" > "$T/$m.olean" 2>/dev/null
  if head -c 6 "$T/$m.olean" | grep -q '#error'; then
    fail=$((fail+1)); echo "  ir 編譯失敗 ${b}：$(head -c 200 "$T/$m.olean")"; continue
  fi
  out=$(timeout 60 "$R" run "$T/$m.olean" main 2>&1)
  if [ "$out" == "$(cat "$exp")" ]; then pass=$((pass+1))
  else fail=$((fail+1)); echo "  ir 輸出不同 ${b}：$(echo "$out" | head -3 | cut -c1-150)"; fi
done
echo "  ir：$pass 個黃金測試在 ruolean 上輸出正確，$fail 個失敗"
# v3.6 --init=LIB：型別與真 Init 相同的 prelude 函式改呼叫 Init 的 IR（List.map、String.append…），輸出必須不變
nrep=$(LEAN0_OPTS="--init-repl=$LEAN_LIB" "$L0" /dev/null | wc -l)
if [ "$nrep" -lt 60 ]; then fail=$((fail+1)); echo "  ir：--init-repl 只找到 $nrep 個可換成 Init 的函式"; fi
ipass=0
for f in tests/*.lean; do
  b=$(basename "$f" .lean); exp=tests/expected/$b.out
  [ -f "$exp" ] || continue
  m=T_${b//[^A-Za-z0-9]/_}
  LEAN0_OPTS="--olean-ir=$m --init=$LEAN_LIB" "$L0" "$f" > "$T/$m.i.olean" 2>/dev/null
  out=$(timeout 60 "$R" run "$T/$m.i.olean" main 2>&1)
  if [ "$out" == "$(cat "$exp")" ]; then ipass=$((ipass+1))
  else fail=$((fail+1)); echo "  ir --init 輸出不同 ${b}：$(echo "$out" | head -3 | cut -c1-150)"; fi
done
echo "  ir：--init（$nrep 個 prelude 函式改用真 Init）下 $ipass 個黃金測試輸出正確"
# v3.5 @[extern] FFI：tests/ffi/*.lean 的 extern 宣告寫成 IR 的 Decl.extern；C 實作以 -DLEAN0_FFI_LEAN_H（lean.h ABI）
# 連進 ruolean 的 lean.h 相容層（leanffi，需要 cargo 與 ruolean 原始碼），用 --native 載入執行
RSRC=${RUOLEAN_SRC:-$(cd "$(dirname "$R")/../.." 2>/dev/null && pwd)}
LINC=${LEAN_INCLUDE:-$(cd "$LEAN_LIB/../../include" 2>/dev/null && pwd)}
if command -v cargo > /dev/null && [ -d "$RSRC/leanffi" ] && [ -f "$LINC/lean/lean.h" ]; then
  printf '#define LEAN0_FFI_LEAN_H\n#include "%s"\n' "$PWD/examples/ffi/c/ffi.c" > "$T/shim.c"
  if (cd "$RSRC/leanffi" && RUOLEAN_FFI_C="$T/shim.c" RUOLEAN_FFI_LIBS= RUOLEAN_FFI_GUI=0 LEAN_INCLUDE="$LINC" \
        CARGO_TARGET_DIR="$T/ffitgt" cargo build --release -q > "$T/cargo.txt" 2>&1); then
    so=$(ls "$T"/ffitgt/release/libruolean_leanffi.so "$T"/ffitgt/release/libruolean_leanffi.dylib 2>/dev/null | head -1)
    for f in tests/ffi/*.lean; do
      b=$(basename "$f" .lean); m=T_ffi_$b
      LEAN0_OPTS=--olean-ir=$m "$L0" "$f" > "$T/$m.olean" 2>/dev/null
      out=$(timeout 60 "$R" run --native "$so" "$T/$m.olean" main 2>&1)
      if [ "$out" == "$(cat "tests/ffi/$b.out")" ]; then echo "  ir：FFI $b 在 ruolean（--native）上輸出正確"
      else fail=$((fail+1)); echo "  ir：FFI $b 輸出不同：$(echo "$out" | head -3 | cut -c1-150)"; fi
    done
  else fail=$((fail+1)); echo "  ir：leanffi 建置失敗：$(tail -3 "$T/cargo.txt")"; fi
else echo "  ir：沒有 cargo、ruolean 原始碼或 lean.h，跳過 FFI"; fi
if [ "${SELF:-0}" = "1" ]; then
  LEAN0_OPTS=--olean-ir=Lean0 "$L0" lean0.lean > "$T/Lean0.olean"
  "$L0" lean0.lean > "$T/native.c"
  timeout 300 "$R" run "$T/Lean0.olean" main lean0.lean > "$T/ruo.c"
  if cmp -s "$T/native.c" "$T/ruo.c"; then echo "  ir：lean0 在 ruolean 上自我編譯，C 輸出與原生逐位元相同"
  else echo "  ir：自我編譯輸出不同"; fail=$((fail+1)); fi
  # IR 的不動點：ruolean 上的 lean0 把自己編成 IR .olean，必須與原生 lean0 產生的 Lean0.olean 逐位元相同
  LEAN0_OPTS=--olean-ir=Lean0 timeout 900 "$R" run "$T/Lean0.olean" main -o "$T/Lean0.ruo.olean" lean0.lean > /dev/null 2>&1
  if cmp -s "$T/Lean0.olean" "$T/Lean0.ruo.olean"; then echo "  ir：ruolean 上的 lean0 把自己編成 IR .olean，與原生產生的逐位元相同（不動點）"
  else echo "  ir：ruolean 上的 lean0 把自己編成的 IR .olean 與原生不同"; fail=$((fail+1)); fi
  # v3.6：用 --init 編的 lean0（呼叫 Init 的 List／String／Array 函式）自我編譯與 IR 不動點
  LEAN0_OPTS="--olean-ir=Lean0 --init=$LEAN_LIB" "$L0" lean0.lean > "$T/Lean0i.olean"
  timeout 300 "$R" run "$T/Lean0i.olean" main lean0.lean > "$T/ruoi.c"
  if cmp -s "$T/native.c" "$T/ruoi.c"; then echo "  ir：--init 版 lean0 在 ruolean 上自我編譯，C 輸出與原生逐位元相同"
  else echo "  ir：--init 版自我編譯輸出不同"; fail=$((fail+1)); fi
  LEAN0_OPTS="--olean-ir=Lean0 --init=$LEAN_LIB" timeout 1500 "$R" run "$T/Lean0i.olean" main -o "$T/Lean0i.ruo.olean" lean0.lean > /dev/null 2>&1
  if cmp -s "$T/Lean0i.olean" "$T/Lean0i.ruo.olean"; then echo "  ir：--init 版 lean0 在 ruolean 上讀真 Init 的 .olean、把自己編成 IR，與原生逐位元相同（不動點）"
  else echo "  ir：--init 版的 IR 不動點不同"; fail=$((fail+1)); fi
  for b in io_hello io_int io_num io_prod io_rc_prog1; do
    f=tests/$b.lean; [ -f "$f" ] || continue
    m=T_${b//[^A-Za-z0-9]/_}
    LEAN0_OPTS=--olean-ir=$m "$L0" "$f" > "$T/$b.native.olean" 2>/dev/null
    LEAN0_OPTS=--olean-ir=$m timeout 120 "$R" run "$T/Lean0.olean" main -o "$T/$b.ruo.olean" "$f" > /dev/null 2>&1
    if cmp -s "$T/$b.native.olean" "$T/$b.ruo.olean"; then echo "  ir：ruolean 上的 lean0 產生 $b 的 IR .olean，與原生相同"
    else echo "  ir：ruolean 上的 lean0 產生 $b 的 IR .olean 與原生不同"; fail=$((fail+1)); fi
  done
fi
[ $fail = 0 ] && echo "ir 測試通過"
exit $((fail > 0))
