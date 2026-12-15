#!/bin/bash
# v3.0 .olean 寫出器測試：
#   1. lean0 對每個模組名稱寫出的空模組 .olean，與 tests/olean/ 裡真 Lean 4.36 產生的檔案逐位元相同
#      （基底位址由模組名稱的雜湊決定，所以不同名稱也檢查了 Name 雜湊與 MurmurHash）。
#   2. FULL=1 且有 lean 時：重新用真 Lean 產生期望檔再比一次；並讓真 Lean `import` lean0 寫出的模組。
set -eu
cd "$(dirname "$0")/.."
L0=${L0:-build/stage2}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
MODS="Empty Foo Main Foo.Bar A.B.C Lean0Out Data.List.Extra"
printf 'def main : IO Unit := pure ()\n' > "$T/src.lean"
fail=0
for m in $MODS; do
  LEAN0_OPTS="--olean=$m" "$L0" "$T/src.lean" > "$T/$m.olean"
  if cmp -s "$T/$m.olean" "tests/olean/$m.olean"; then echo "  ${m}：與真 Lean 逐位元相同"
  else echo "  ${m}：不同！"; fail=1; fi
done
if [ "${FULL:-0}" = "1" ] && command -v lean > /dev/null; then
  for m in $MODS; do
    d="$T/real"; f="$d/$(echo "$m" | tr . /).lean"; mkdir -p "$(dirname "$f")"; : > "$f"
    (cd "$d" && lean -R . -o "$T/real_$m.olean" "${f#$d/}")
    cmp -s "$T/real_$m.olean" "tests/olean/$m.olean" || { echo "  ${m}：tests/olean 與真 Lean 不同"; fail=1; }
  done
  mkdir -p "$T/lib/Foo"
  cp "$T/Foo.Bar.olean" "$T/lib/Foo/Bar.olean"
  printf 'import Foo.Bar\n#eval 1 + 1\n' > "$T/Use.lean"
  out=$(cd "$T" && LEAN_PATH="$T/lib:$(lean --print-libdir)" lean Use.lean 2>&1)
  if [ "$out" = "2" ]; then echo "  真 Lean import lean0 寫出的 Foo.Bar.olean 成功"
  else echo "  真 Lean import 失敗：$out"; fail=1; fi
fi
if [ -n "${RUOLEAN:-}" ]; then
  if "$RUOLEAN" inspect "$T/Foo.Bar.olean" | grep -q "Lean.deprecatedModuleExt"; then echo "  ruolean inspect 讀得懂 lean0 寫出的 .olean"
  else echo "  ruolean inspect 失敗"; fail=1; fi
fi
[ $fail = 0 ] && echo "olean 測試通過"
exit $fail
