#!/bin/bash
# v3.7–v3.9 #check 測試（需要 Lean 4.36 的 lib/lean，也就是 Init 的 .olean；沒有就跳過）：
#   1. tests/check/basic.lean：lean0 的 `LEAN0_OPTS=--check=LIB` 輸出必須與真 Lean 的輸出（basic.out）完全相同。
#   2. tests/check/notation.lean（v3.8）：記法、排版器、match、結構實例等 96 條，也必須完全相同。
#   3. tests/check/elab.lean（v3.9）：型別類別合成、運算子、強制轉型、預設 instance、if／let／⟨⟩／索引等 186 條，也必須完全相同。
#   4. tests/check/dmatch.lean（v3.20）：依值 match（Vec 的 head／tail／map 與它們的 matcher），也必須完全相同。
#   5. tests/check/eqns.lean（v3.25）：逐分支等式定理 f.eq_i 的型別（binder 名稱、隱式參數），也必須完全相同。
#   6. tests/check/init_sample.lean：從 Init 每 23 個常數取一個（共 1810 個）的 #check，
#      與真 Lean 的輸出逐條比對，相同的條數不能低於 init_sample.min（只能往上調）。
# 環境變數：LEAN_LIB=Lean 4.36 的 lib/lean（預設用 PATH 上 lean 的 --print-libdir）。
set -u
cd "$(dirname "$0")/.."
L0=${L0:-build/stage2}
LIB=${LEAN_LIB:-}
if [ -z "$LIB" ] && command -v lean > /dev/null 2>&1; then LIB=$(lean --print-libdir 2>/dev/null || true); fi
if [ -z "$LIB" ] || [ ! -f "$LIB/Init.olean" ]; then echo "  check：沒有 Lean 4.36 的 Init.olean，跳過"; exit 0; fi
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
fail=0
LEAN0_OPTS="--check=$LIB" "$L0" tests/check/basic.lean > "$T/basic.out" 2>&1
if diff -q tests/check/basic.out "$T/basic.out" > /dev/null; then
  echo "  check：basic.lean 的 $(grep -c '^#check' tests/check/basic.lean) 條 #check 與真 Lean 完全相同"
else
  fail=1; echo "  check：basic.lean 與真 Lean 不同"; diff tests/check/basic.out "$T/basic.out" | head -20
fi
LEAN0_OPTS="--check=$LIB" "$L0" tests/check/notation.lean > "$T/notation.out" 2>&1
if diff -q tests/check/notation.out "$T/notation.out" > /dev/null; then
  echo "  check：notation.lean 的 $(grep -c '^#check' tests/check/notation.lean) 條 #check（記法、排版、match…）與真 Lean 完全相同"
else
  fail=1; echo "  check：notation.lean 與真 Lean 不同"; diff tests/check/notation.out "$T/notation.out" | head -20
fi
LEAN0_OPTS="--check=$LIB" "$L0" tests/check/elab.lean > "$T/elab.out" 2>&1
if diff -q tests/check/elab.out "$T/elab.out" > /dev/null; then
  echo "  check：elab.lean 的 $(grep -c '^#check' tests/check/elab.lean) 條 #check（型別類別、運算子、強制轉型…）與真 Lean 完全相同"
else
  fail=1; echo "  check：elab.lean 與真 Lean 不同"; diff tests/check/elab.out "$T/elab.out" | head -20
fi
LEAN0_OPTS="--check=$LIB" "$L0" tests/check/dmatch.lean > "$T/dmatch.out" 2>&1
if diff -q tests/check/dmatch.out "$T/dmatch.out" > /dev/null; then
  echo "  check：dmatch.lean 的 $(grep -c '^#check' tests/check/dmatch.lean) 條 #check（依值 match）與真 Lean 完全相同"
else
  fail=1; echo "  check：dmatch.lean 與真 Lean 不同"; diff tests/check/dmatch.out "$T/dmatch.out" | head -20
fi
LEAN0_OPTS="--check=$LIB" "$L0" tests/check/eqns.lean > "$T/eqns.out" 2>&1
if diff -q tests/check/eqns.out "$T/eqns.out" > /dev/null; then
  echo "  check：eqns.lean 的 $(grep -c '^#check' tests/check/eqns.lean) 條 #check（逐分支等式定理 f.eq_i）與真 Lean 完全相同"
else
  fail=1; echo "  check：eqns.lean 與真 Lean 不同"; diff tests/check/eqns.out "$T/eqns.out" | head -20
fi
LEAN0_OPTS="--check=$LIB" "$L0" tests/check/init_sample.lean > "$T/init.out" 2>&1
read ok total < <(python3 tools/check_cmp.py tests/check/init_sample.out "$T/init.out" "${CHECK_DIFF:-/dev/null}")
min=$(cat tests/check/init_sample.min)
echo "  check：Init 抽樣 $ok / $total 條與真 Lean 相同（門檻 ${min}）"
if [ "$ok" -lt "$min" ]; then fail=1; echo "  check：Init 抽樣相同的條數低於門檻"; fi
exit $fail
