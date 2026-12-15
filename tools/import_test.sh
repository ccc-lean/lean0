#!/bin/bash
# v3.3 真 Lean 匯入測試（需要 Lean 4.36 的 lean 與 leanchecker；沒有就跳過）：
#   1. 每個黃金測試用 `LEAN0_OPTS=--olean-ir=模組名` 編成 .olean（IR＋kernel 常數），
#      寫一個 `import 模組名` 再 `#eval main` 的檔案交給真 Lean，輸出必須與 tests/expected 相同；
#      同一個 .olean 再交給 leanchecker 重新做 kernel 檢查。
#   2. tests/import/*.use.lean：先把同名的 tests/X.lean 編成模組 X，再用真 Lean 執行 use 檔，
#      輸出必須與 tests/import/*.use.out 相同（#check 與 #eval 匯出的純函式）。
#   3. tests/import/*.cmp（v3.4）：tests/X.lean 由真 Lean 與 lean0 各編一次，用 tools/olean_cmp.lean 比對
#      lean0 寫出的 kernel 常數（inductive、建構子、遞迴子、casesOn、below、brecOn、投影…）與編譯器快取。
#   4. SELF=1 時：lean0 自己編成 Lean0.olean，真 Lean import 後 #eval lean0 的函式，並跑 leanchecker。
# 環境變數：LEAN_BIN=lean 執行檔（預設 PATH 上的 lean），LEANCHECKER=leanchecker（預設 PATH 上的，或 lean 安裝目錄的 bin/）。
set -u
cd "$(dirname "$0")/.."
# macOS 沒有 timeout（coreutils 裝的是 gtimeout）；兩個都沒有就不限時直接執行
if ! command -v timeout > /dev/null 2>&1; then
  if command -v gtimeout > /dev/null 2>&1; then timeout() { gtimeout "$@"; }
  else timeout() { shift; "$@"; }; fi
fi
L0=${L0:-build/stage2}
LEAN=${LEAN_BIN:-$(command -v lean || true)}
# elan 的 lean／leanchecker 是代理程式，會依目前目錄的 lean-toolchain 選版本；之後會在暫存目錄執行，
# 所以先在 repo 目錄換成實際的執行檔（否則會用到預設工具鏈，例如 4.37，讀 4.36 的 .olean 會說 incompatible header）
if [ -n "$LEAN" ]; then
  p=$("$LEAN" --print-prefix 2>/dev/null)
  [ -n "$p" ] && [ -x "$p/bin/lean" ] && LEAN="$p/bin/lean"
fi
LC=${LEANCHECKER:-}
if [ -z "$LC" ] && [ -n "$LEAN" ]; then
  p=$("$LEAN" --print-prefix 2>/dev/null)
  [ -x "$p/bin/leanchecker" ] && LC="$p/bin/leanchecker"
fi
[ -z "$LC" ] && LC=$(command -v leanchecker || true)
if [ -z "$LEAN" ] || [ -z "$LC" ] || ! "$LEAN" --version 2>/dev/null | grep -q "4\.36\."; then
  echo "  import：沒有 Lean 4.36 的 lean／leanchecker，跳過"; exit 0
fi
# leanchecker 用 PATH 上的 lean --print-prefix 找 Init；在暫存目錄裡 elan 代理會選預設工具鏈，所以固定 sysroot
export LEAN_SYSROOT=$("$LEAN" --print-prefix)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
export LEAN_PATH="$T"
pass=0; fail=0; chk=0
for f in tests/*.lean; do
  b=$(basename "$f" .lean); exp=tests/expected/$b.out
  [ -f "$exp" ] || continue
  m=T_${b//[^A-Za-z0-9]/_}
  LEAN0_OPTS=--olean-ir=$m "$L0" "$f" > "$T/$m.olean" 2>/dev/null
  if head -c 6 "$T/$m.olean" | grep -q '#error'; then
    fail=$((fail+1)); echo "  import 編譯失敗 $b"; continue
  fi
  if grep -q "^def main (" "$f"; then ev='#eval (do let _ ← main []; pure () : IO Unit)'; else ev='#eval main'; fi
  printf 'import %s\n%s\n' "$m" "$ev" > "$T/U_$m.lean"
  out=$(timeout 120 "$LEAN" "$T/U_$m.lean" 2>&1)
  if [ "$out" == "$(cat "$exp")" ]; then pass=$((pass+1))
  else fail=$((fail+1)); echo "  import 輸出不同 ${b}：$(echo "$out" | head -3 | cut -c1-150)"; fi
  if (cd "$T" && timeout 120 "$LC" "$m" > "$T/lc.txt" 2>&1); then chk=$((chk+1))
  else fail=$((fail+1)); echo "  leanchecker 不通過 ${b}：$(head -3 "$T/lc.txt")"; fi
done
echo "  import：$pass 個黃金測試在真 Lean import 後 #eval main 輸出正確，$chk 個通過 leanchecker，$fail 個失敗"
for u in tests/import/*.use.lean; do
  [ -f "$u" ] || continue
  b=$(basename "$u" .use.lean)
  LEAN0_OPTS=--olean-ir=$b "$L0" "tests/$b.lean" > "$T/$b.olean" 2>/dev/null
  cp "$u" "$T/U_$b.lean"
  out=$(cd "$T" && timeout 120 "$LEAN" "U_$b.lean" 2>&1)
  if [ "$out" == "$(cat "tests/import/$b.use.out")" ] && (cd "$T" && timeout 120 "$LC" "$b" > /dev/null 2>&1); then
    echo "  import：$b 的匯出函式在真 Lean 中 #check／#eval 正確"
  else fail=$((fail+1)); echo "  import：$b 的匯出函式結果不同：$(echo "$out" | head -3 | cut -c1-150)"; fi
done
# v3.5 @[extern] FFI：lean0 --ffi-glue 產生真 Lean 直譯器要找的轉接函式（l_ 加上名稱編碼），
# 與 C 實作（-DLEAN0_FFI_LEAN_H）編成 .so，用 lean --load-dynlib 執行 main
LINC=$("$LEAN" --print-prefix 2>/dev/null)/include
CC0=${CC:-cc}
if [ -f "$LINC/lean/lean.h" ] && command -v "${CC0%% *}" > /dev/null; then
  for f in tests/ffi/*.lean; do
    [ -f "$f" ] || continue
    b=$(basename "$f" .lean)
    LEAN0_OPTS=--olean-ir=$b "$L0" "$f" > "$T/$b.olean" 2>/dev/null
    LEAN0_OPTS=--ffi-glue "$L0" "$f" > "$T/glue_$b.c"
    printf 'import %s\n#eval main\n' "$b" > "$T/U_$b.lean"
    # macOS 的 .so 不能留未定義符號，lean_* 由載入它的 lean 行程提供
    UNDEF=""; [ "$(uname)" = "Darwin" ] && UNDEF="-undefined dynamic_lookup"
    if $CC0 -shared -fPIC $UNDEF -DLEAN0_FFI_LEAN_H -I "$LINC" examples/ffi/c/ffi.c "$T/glue_$b.c" -o "$T/ffi_$b.so" 2> "$T/cc.txt"; then
      out=$(cd "$T" && timeout 120 "$LEAN" --load-dynlib="$T/ffi_$b.so" "U_$b.lean" 2>&1)
      if [ "$out" == "$(cat "tests/ffi/$b.out")" ]; then echo "  import：FFI $b 在真 Lean（--load-dynlib）上輸出正確"
      else fail=$((fail+1)); echo "  import：FFI $b 輸出不同：$(echo "$out" | head -3 | cut -c1-150)"; fi
    else fail=$((fail+1)); echo "  import：FFI $b 的 .so 編譯失敗：$(head -3 "$T/cc.txt")"; fi
  done
else echo "  import：沒有 lean.h 或 C 編譯器，跳過 FFI"; fi
# v3.4 tests/import/*.cmp：同一個 tests/X.lean 由真 Lean 與 lean0 各編一次，lean0 寫出的常數與編譯器快取必須與真 Lean 的相同
for c in tests/import/*.cmp; do
  [ -f "$c" ] || continue
  b=$(basename "$c" .cmp)
  mkdir -p "$T/ref_$b"
  cp "tests/$b.lean" "$T/ref_$b/$b.lean"
  LEAN0_OPTS=--olean-ir=$b "$L0" "tests/$b.lean" > "$T/$b.olean" 2>/dev/null
  if (cd "$T/ref_$b" && timeout 300 "$LEAN" -o "$b.olean" "$b.lean" > /dev/null 2>&1) &&
     out=$(timeout 300 "$LEAN" --run tools/olean_cmp.lean "$T/ref_$b/$b.olean" "$T/$b.olean" 2>&1) && echo "$out" | grep -q "olean_cmp ok"; then
    echo "  import：$b 的常數與編譯器快取與真 Lean 編出的相同（$(echo "$out" | head -1)）"
  else fail=$((fail+1)); echo "  import：$b 與真 Lean 編出的不同：$(echo "$out" | head -5 | cut -c1-200)"; fi
done
if [ "${SELF:-0}" = "1" ]; then
  LEAN0_OPTS=--olean-ir=Lean0 "$L0" lean0.lean > "$T/Lean0.olean"
  printf 'import Lean0\n#check startsWith\n#eval startsWith "lean0 rocks" "lean0"\n#eval strToNat "1234" 0 0\n' > "$T/U_Lean0.lean"
  out=$(cd "$T" && timeout 300 "$LEAN" U_Lean0.lean 2>&1)
  want=$(printf 'startsWith (s p : String) : Bool\ntrue\n1234')
  if [ "$out" == "$want" ] && (cd "$T" && timeout 300 "$LC" Lean0 > /dev/null 2>&1); then
    echo "  import：真 Lean import lean0 自己的 IR .olean，#eval lean0 的函式正確，leanchecker 通過"
  else fail=$((fail+1)); echo "  import：Lean0 匯入失敗：$(echo "$out" | head -3 | cut -c1-150)"; fi
  # v3.4 lean0 自己的型別：與真 Lean 編 lean0.lean 寫出的常數、快取逐項比對
  mkdir -p "$T/ref_Lean0"; cp lean0.lean "$T/ref_Lean0/Lean0.lean"
  if (cd "$T/ref_Lean0" && timeout 600 "$LEAN" -o Lean0.olean Lean0.lean > /dev/null 2>&1) &&
     out=$(timeout 300 "$LEAN" --run tools/olean_cmp.lean "$T/ref_Lean0/Lean0.olean" "$T/Lean0.olean" 2>&1) && echo "$out" | grep -q "olean_cmp ok"; then
    echo "  import：lean0 自己的型別與真 Lean 編出的相同（$(echo "$out" | head -1)）"
  else fail=$((fail+1)); echo "  import：lean0 自己的型別與真 Lean 編出的不同：$(echo "$out" | head -5 | cut -c1-200)"; fi
fi
[ $fail = 0 ] && echo "import 測試通過"
exit $((fail > 0))
