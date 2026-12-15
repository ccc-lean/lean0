#!/bin/bash
# v3.10 宣告的 elaboration 測試（需要 Lean 4.36 的 lib/lean；有 lean 與 leanchecker 時多做 olean 的檢查）：
#   1. tests/decl/X.lean 用 `LEAN0_OPTS=--check=LIB` 跑一遍（def／theorem／namespace／variable… 加進環境，#check 印出），
#      輸出必須與真 Lean 的輸出 tests/decl/X.out 完全相同。
#   2. 同一個檔案用 `LEAN0_OPTS="--check=LIB --elab-olean=X"` 寫成 X.olean：
#      leanchecker 要接受（kernel 重新檢查每個常數），
#      而且用 tools/olean_cmp.lean 與真 Lean 編同一個檔案的 X.olean 比對，每個常數的型別與值都要相同；
#      tools/olean_ents.lean 印出的環境擴充項目（reducibility、instance、simp、class、match…）排序後也要相同。
# 環境變數：LEAN_LIB=lib/lean（預設用 PATH 上 lean 的 --print-libdir）、LEAN_BIN、LEANCHECKER。
set -u
cd "$(dirname "$0")/.."
if ! command -v timeout > /dev/null 2>&1; then
  if command -v gtimeout > /dev/null 2>&1; then timeout() { gtimeout "$@"; }
  else timeout() { shift; "$@"; }; fi
fi
L0=${L0:-build/stage2}
LIB=${LEAN_LIB:-}
if [ -z "$LIB" ] && command -v lean > /dev/null 2>&1; then LIB=$(lean --print-libdir 2>/dev/null || true); fi
if [ -z "$LIB" ] || [ ! -f "$LIB/Init.olean" ]; then echo "  decl：沒有 Lean 4.36 的 Init.olean，跳過"; exit 0; fi
LEAN=${LEAN_BIN:-$(command -v lean || true)}
if [ -n "$LEAN" ]; then
  p=$("$LEAN" --print-prefix 2>/dev/null)
  [ -n "$p" ] && [ -x "$p/bin/lean" ] && LEAN="$p/bin/lean"
fi
LC=${LEANCHECKER:-}
if [ -z "$LC" ] && [ -n "$LEAN" ]; then
  p=$("$LEAN" --print-prefix 2>/dev/null)
  [ -x "$p/bin/leanchecker" ] && LC="$p/bin/leanchecker"
fi
OLEAN=1
if [ -z "$LEAN" ] || [ -z "$LC" ] || ! "$LEAN" --version 2>/dev/null | grep -q "4\.36\."; then OLEAN=0; fi
[ "$OLEAN" = "1" ] && export LEAN_SYSROOT=$("$LEAN" --print-prefix)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
fail=0
for f in ${DECL_FILES:-tests/decl/*.lean}; do
  b=$(basename "$f" .lean)
  LEAN0_OPTS="--check=$LIB" timeout 120 "$L0" "$f" > "$T/$b.out" 2>&1
  if diff -q "tests/decl/$b.out" "$T/$b.out" > /dev/null; then
    msg="$(grep -c '^#check' "$f") 條 #check 與真 Lean 相同"
  else
    fail=1; echo "  decl：$b.lean 的 #check 與真 Lean 不同"; diff "tests/decl/$b.out" "$T/$b.out" | head -20; continue
  fi
  if [ "$OLEAN" = "0" ]; then echo "  decl：${b}：${msg}（沒有 lean／leanchecker，跳過 olean）"; continue; fi
  mkdir -p "$T/l0_$b" "$T/ref_$b"
  LEAN0_OPTS="--check=$LIB --elab-olean=$b" timeout 120 "$L0" "$f" > "$T/l0_$b/$b.olean" 2>/dev/null
  if ! (cd "$T/l0_$b" && LEAN_PATH="$T/l0_$b" timeout 300 "$LC" "$b" > "$T/lc.txt" 2>&1); then
    fail=1; echo "  decl：$b.olean 沒有通過 leanchecker：$(head -3 "$T/lc.txt" | cut -c1-200)"; continue
  fi
  cp "$f" "$T/ref_$b/$b.lean"
  if (cd "$T/ref_$b" && timeout 300 "$LEAN" -o "$b.olean" "$b.lean" > /dev/null 2>&1) &&
     out=$(timeout 300 "$LEAN" --run tools/olean_cmp.lean "$T/ref_$b/$b.olean" "$T/l0_$b/$b.olean" --all 2>&1) && echo "$out" | grep -q "olean_cmp ok"; then
    n=$(echo "$out" | grep '個常數相同' | head -1 | sed 's/olean_cmp：\([0-9]*\) 個常數相同.*/\1/')
    ax=$(echo "$out" | grep '記法輔助常數' | sed 's/olean_cmp：\([0-9]*\) 個.*/\1/')
    timeout 300 "$LEAN" --run tools/olean_ents.lean "$T/ref_$b/$b.olean" 2>&1 | sort > "$T/ents_ref.txt"
    timeout 300 "$LEAN" --run tools/olean_ents.lean "$T/l0_$b/$b.olean" 2>&1 | sort > "$T/ents_l0.txt"
    if ! diff -q "$T/ents_ref.txt" "$T/ents_l0.txt" > /dev/null; then
      fail=1; echo "  decl：$b 的環境擴充項目與真 Lean 不同："; diff "$T/ents_ref.txt" "$T/ents_l0.txt" | head -10; continue
    fi
    m=$(wc -l < "$T/ents_ref.txt" | tr -d ' ')
    echo "  decl：${b}：${msg}；寫出的 .olean 通過 leanchecker，${n} 個常數的型別與值、${m} 筆環境擴充項目與真 Lean 相同${ax:+（另有 ${ax} 個記法的 macroRules／unexpander 輔助常數尚未產生）}"
  else
    fail=1; echo "  decl：$b 的常數與真 Lean 不同：$(echo "$out" | head -6 | cut -c1-200)"
  fi
done
[ "$fail" = "0" ] && echo "decl 測試通過"
exit $fail
