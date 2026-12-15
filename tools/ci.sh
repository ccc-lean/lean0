#!/bin/bash
# lean0 本地 CI：完整自舉（FULL=1，含真 Lean 差異比對）+ lake0 範例建置
# 用法：tools/ci.sh [--fast]   （--fast 時跳過 FULL=1，用黃金檔比對）
set -eu
cd "$(dirname "$0")/.."

if [ "${1:-}" = "--fast" ]; then
  echo "[ci 1/3] bootstrap（黃金檔模式）"
  ./bootstrap.sh
else
  echo "[ci 1/3] bootstrap（FULL=1，與真 Lean 差異比對）"
  FULL=1 ./bootstrap.sh
fi

echo "[ci 2/3] lake0 範例專案（分檔編譯、增量快取、test、依賴、--concat 相容、跨模組 GC、FFI、git 依賴）"
( cd examples/demo && ../../tools/lake0 build > /dev/null && ./build/demo > /dev/null \
    && ../../tools/lake0 build > /dev/null && ../../tools/lake0 test > /dev/null \
    && ../../tools/lake0 build --concat > /dev/null && ./build/demo > /dev/null )
echo "  demo：分檔建置、快取、test、--concat 成功"
( cd examples/multi && ../../tools/lake0 build > /dev/null && ./build/multi > /dev/null \
    && ../../tools/lake0 build --concat > /dev/null && ./build/multi > /dev/null \
    && ../../tools/lake0 test > /dev/null )
echo "  multi：路徑依賴（../lib）、分檔與 --concat 輸出一致、test 成功"
( cd examples/gcmulti && ../../tools/lake0 build > /dev/null \
    && [ "$(./build/gcmulti)" = "$(printf '1776000\n1992')" ] \
    && [ "$(LEAN0_GC=8192 ./build/gcmulti)" = "$(printf '1776000\n1992')" ] \
    && [ "$(LEAN0_GC=0 ./build/gcmulti)" = "$(printf '1776000\n1992')" ] )
echo "  gcmulti：分檔編譯下跨模組物件在高壓 GC（LEAN0_GC=8192）下存活、輸出一致"
( cd examples/ffi && ../../tools/lake0 build > /dev/null \
    && [ "$(./build/ffi | sed -n 3p)" = "0nael" ] && ../../tools/lake0 test > /dev/null \
    && ../../tools/lake0 build --concat > /dev/null && [ "$(./build/ffi | sed -n 6p)" = "[0, 1, 4, 9, 16]" ] )
echo "  ffi（v2.7）：@[extern] 綁定 C 函式、csrc 連結、跨模組函式當值、分檔與 --concat 一致"
bash tools/lake_git_test.sh
echo "  olean（v3.0）：空模組 .olean 與真 Lean 逐位元相同"
L0=build/stage2 bash tools/olean_test.sh
echo "  ir（v3.1–v3.2）：黃金測試編成 Lean IR 在 ruolean 上執行（有 RUOLEAN 與 LEAN_LIB 才跑；SELF=1 加自我編譯與不動點）"
L0=build/stage2 bash tools/ir_test.sh
echo "  import（v3.3）：真 Lean import lean0 產出的 .olean，#eval main 與匯出的純函式，leanchecker 重新檢查（有 Lean 4.36 才跑）"
L0=build/stage2 bash tools/import_test.sh
echo "  check（v3.7）：#check 讀 Init 的 .olean，推導型別並照 Lean 的格式印出，與真 Lean 比對（有 Init.olean 才跑）"
L0=build/stage2 bash tools/check_test.sh
echo "  decl（v3.10）：def／theorem／namespace／variable／match 的 elaboration，寫出的 .olean 交給 leanchecker，常數與真 Lean 比對（有 Init.olean 才跑）"
L0=build/stage2 bash tools/decl_test.sh

echo "[ci 3/3] 效能門檻（stage2 編譯 fib / lean0）"
tools/bench.sh --check 3
echo "CI 全部通過"
