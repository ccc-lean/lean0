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
