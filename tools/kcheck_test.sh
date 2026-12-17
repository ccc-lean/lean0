#!/bin/bash
# v3.29 kernel 檢查測試：lean0 推導 tests/kcheck/*.lean 寫出 .olean，
# 再用真 Lean 的 kernel（tools/kcheck.lean）逐一檢查每個 theorem／def 的值。
#   LEAN_LIB=$(lean --print-libdir) bash tools/kcheck_test.sh
set -eu
cd "$(dirname "$0")/.."
L0=${L0:-build/stage2}
LEAN=${LEAN:-lean}
LIB=${LEAN_LIB:-$($LEAN --print-libdir)}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
fail=0
for f in tests/kcheck/*.lean; do
  m=$(basename "$f" .lean)
  LEAN0_OPTS="--check=$LIB --elab-olean=$m" "$L0" "$f" > "$T/$m.olean"
  if out=$($LEAN --run tools/kcheck.lean "$T/$m.olean" 2>&1); then echo "  ${m}：$out"
  else echo "  ${m}：失敗"; echo "$out" | sed 's/^/    /'; fail=1; fi
done
[ $fail = 0 ] && echo "kcheck 測試通過"
exit $fail
