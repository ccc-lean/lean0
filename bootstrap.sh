#!/bin/sh
# 自举流程（一键）：
#   阶段0  解释执行的 lean0 编译 lean0 自身（种子）  -> build/stage1.c
#   阶段1  stage1 编译 lean0                          -> build/stage2.c
#   阶段2  stage2 编译 lean0（不动点检查）            -> build/stage3.c
#   校验   解释执行与原生的输出必须逐字节相同（fib 与用户指定的两种命令形式）
#   测试   tests/*.lean：输出与黄金檔 tests/expected/ 比对
#          tests/io_*.lean：完整输出与黄金檔比对
#          unit/neg/*.lean：必须被 lean0 拒绝（输出 #error）
#
# 默认模式（快）：比对黄金檔，负面测试只用原生 stage2。
# FULL=1 模式：额外用真正的 Lean 做即时比对，并更新黃金檔。
# 任何一步不一致都会立即失败（set -e + cmp）。
set -eu
cd "$(dirname "$0")"
# 編譯器在整個 token 串列上遞迴，lean0.lean 變大後 8MB 的預設堆疊會不夠：盡量放大
ulimit -s unlimited 2>/dev/null || ulimit -s 65520 2>/dev/null || true
LEAN=${LEAN:-lean}
CC=${CC:-cc}
FULL=${FULL:-0}
mkdir -p build tests/expected

if command -v python3 > /dev/null; then
  echo "[-] runtime/prelude.c 與 lean0.lean 的 prelude 必須同步"
  python3 tools/genprelude.py --check
fi

echo "[0] 解释执行 lean0 编译 lean0 自身（种子）-> build/stage1.c"
$LEAN --run lean0.lean lean0.lean > build/stage1.c 2> build/stage1.err || { cat build/stage1.err; exit 1; }
# 真 Lean 的警告（例如未使用的變數）會印到 stdout，混進種子的 C 輸出；lean0.lean 必須沒有任何警告
if grep -q '^lean0.lean:[0-9]*:[0-9]*: warning' build/stage1.c; then grep '^lean0.lean:[0-9]*:[0-9]*: warning' build/stage1.c | head -5; echo "lean0.lean 有 Lean 警告，請先消除"; exit 1; fi
# Lean 的 PANIC 不會中止程式，但代表種子跟 C runtime 的行為可能不同，視為失敗
if grep -q PANIC build/stage1.err; then head -5 build/stage1.err; echo "種子編譯出現 PANIC"; exit 1; fi
if command -v python3 > /dev/null; then
  # Apple clang 預設括號巢狀上限 256 層；產生的 C 要留在 200 層以內
  python3 tools/cdepth.py build/stage1.c
fi
$CC -O2 -w build/stage1.c -o build/stage1

echo "[1] stage1 编译 lean0 -> build/stage2.c"
./build/stage1 lean0.lean > build/stage2.c
cmp build/stage1.c build/stage2.c
$CC -O2 -w build/stage2.c -o build/stage2

echo "[2] stage2 编译 lean0 -> build/stage3.c（不动点）"
./build/stage2 lean0.lean > build/stage3.c
cmp build/stage2.c build/stage3.c

echo "[3] fib：解释执行 与 stage2 的 C 必须相同"
$LEAN --run lean0.lean fib.lean > build/fib_lean.c
./build/stage2 fib.lean > build/fib_stage2.c
cmp build/fib_lean.c build/fib_stage2.c
$CC -w build/fib_lean.c -o build/fib
RESULT=$(./build/fib)
[ "$RESULT" = "6765" ] || { echo "fib 结果错误: $RESULT"; exit 1; }

echo "[3b] LEAN0_MEM：記憶體統計（GC）"
LEAN0_MEM=1 ./build/stage2 fib.lean > /dev/null 2> build/mem_fib.txt
grep -q '\[lean0-mem\] total=' build/mem_fib.txt || { echo "fib 未輸出記憶體統計"; exit 1; }
LEAN0_MEM=1 ./build/stage2 lean0.lean > /dev/null 2> build/mem_lean0.txt
grep -q '\[lean0-mem\] total=' build/mem_lean0.txt || { echo "編譯 lean0 未輸出記憶體統計"; exit 1; }
echo "  fib: $(cat build/mem_fib.txt)"
echo "  lean0: $(cat build/mem_lean0.txt)"

echo "[3c] GC（v2.2）：關閉回收／高壓回收下編譯 lean0 的輸出必須與不動點逐位元相同"
LEAN0_GC=0 ./build/stage2 lean0.lean > build/stage3_nogc.c
cmp build/stage3.c build/stage3_nogc.c
LEAN0_GC=262144 ./build/stage2 lean0.lean > build/stage3_gcstress.c
cmp build/stage3.c build/stage3_gcstress.c
./build/stage2 tests/io_gc_long.lean > build/gc_long.c
$CC -O2 -w build/gc_long.c -o build/gc_long
# GC 最小門檻預設 64MB；這裡固定 32MB，檢查長時間配置時記憶體仍然有界
LEAN0_MEM=1 LEAN0_GC=33554432 ./build/gc_long > /dev/null 2> build/mem_gc_long.txt
PEAK=$(sed -E 's/.*peak=([0-9]+).*/\1/' build/mem_gc_long.txt)
[ "$PEAK" -le 67108864 ] || { echo "io_gc_long 記憶體峰值超過 64MB：$(cat build/mem_gc_long.txt)"; exit 1; }
echo "  io_gc_long: $(cat build/mem_gc_long.txt)"

echo "[4] 用户指定的两种命令形式输出必须一致（解释执行）"
$LEAN --run lean0.lean lean0.lean fib.lean > build/fibX.c
$CC -w build/fibX.c -o build/fibX
$LEAN --run lean0.lean fib.lean > build/fibY.c
$CC -w build/fibY.c -o build/fibY
cmp build/fibX.c build/fibY.c
[ "$(./build/fibX)" = "$(./build/fibY)" ]

echo "[5] tests/*.lean：与黄金檔（真正的 Lean 结果）比较"
for t in tests/*.lean; do
  name=$(basename "$t" .lean)
  case "$name" in io_*) continue;; esac
  ./build/stage2 "$t" > build/t_$name.c
  $CC -w build/t_$name.c -o build/t_$name -lm
  OUT=$(./build/t_$name)
  if [ "$FULL" = "1" ]; then
    # 真正的 Lean 要求 main 的类型是 IO，所以参考版本把 main 改名为 entry 再 #eval
    sed 's/^def main :/def entry :/' "$t" > build/ref_$name.lean
    printf '\n#eval entry\n' >> build/ref_$name.lean
    REF=$($LEAN build/ref_$name.lean | tail -n 1)
    [ "$REF" = "$OUT" ] || { echo "$name 与真正的 Lean 不一致: lean=$REF ours=$OUT"; exit 1; }
    echo "$OUT" > tests/expected/$name.out
  fi
  [ "$OUT" = "$(cat tests/expected/$name.out)" ] || { echo "$name 与黄金檔不一致: 期望 $(cat tests/expected/$name.out) 得到 $OUT"; exit 1; }
  echo "  $name = $OUT"
done

echo "[5b] tests/io_*.lean：完整输出与黄金檔比较"
for t in tests/io_*.lean; do
  name=$(basename "$t" .lean)
  ./build/stage2 "$t" > build/t_$name.c
  if command -v python3 > /dev/null; then python3 tools/cdepth.py build/t_$name.c; fi
  $CC -w build/t_$name.c -o build/t_$name -lm
  OUT=$(./build/t_$name)
  if [ "$FULL" = "1" ]; then
    REF=$($LEAN --run "$t")
    [ "$REF" = "$OUT" ] || { echo "$name 与真正的 Lean 输出不一致"; exit 1; }
    printf '%s\n' "$OUT" > tests/expected/$name.out
  fi
  [ "$OUT" = "$(cat tests/expected/$name.out)" ] || { echo "$name 与黄金檔不一致"; exit 1; }
  echo "  $name 输出一致 ($(echo "$OUT" | wc -l) 行)"
done

echo "[6] unit/neg/*.lean：必须被 lean0 拒绝"
for t in unit/neg/*.lean; do
  name=$(basename "$t" .lean)
  OURS=$(./build/stage2 "$t" 2>/dev/null | head -c 6)
  [ "$OURS" = "#error" ] || { echo "$name: lean0 没有拒绝 (输出: $OURS)"; exit 1; }
  if [ "$FULL" = "1" ]; then
    if $LEAN "$t" >/dev/null 2>&1; then echo "$name: 真正的 Lean 没有拒绝"; exit 1; fi
  fi
  echo "  $name 被拒绝"
done

echo "全部通过：自举成立，fib 输出 $RESULT"
