#!/bin/sh
# 自举流程（一键）：
#   阶段0  解释执行的 lean0 编译 lean0 自身  -> build/stage1.c
#   阶段1  stage1 编译 lean0                  -> build/stage2.c
#   阶段2  stage2 编译 lean0（不动点检查）    -> build/stage3.c
#   校验   fib：解释执行 与 stage2 产生的 C 必须逐字节相同，运行结果为 6765
# 任何一步不一致都会立即失败（set -e + cmp）。
set -eu
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
CC=${CC:-cc}
mkdir -p build

echo "[0] 解释执行 lean0 编译 lean0 自身 -> build/stage1.c"
$LEAN --run lean0.lean lean0.lean > build/stage1.c
$CC -O2 -w build/stage1.c -o build/stage1.o

echo "[1] stage1 编译 lean0 -> build/stage2.c"
./build/stage1.o lean0.lean > build/stage2.c
cmp build/stage1.c build/stage2.c
$CC -O2 -w build/stage2.c -o build/stage2.o

echo "[2] stage2 编译 lean0 -> build/stage3.c（不动点）"
./build/stage2.o lean0.lean > build/stage3.c
cmp build/stage2.c build/stage3.c

echo "[3] fib：解释执行 与 stage2 的 C 必须相同"
$LEAN --run lean0.lean fib.lean > build/fib_lean.c
./build/stage2.o fib.lean > build/fib_stage2.c
cmp build/fib_lean.c build/fib_stage2.c
$CC -w build/fib_lean.c -o build/fib.o
RESULT=$(./build/fib.o)
[ "$RESULT" = "6765" ] || { echo "fib 结果错误: $RESULT"; exit 1; }

echo "[4] 用户指定的两种命令形式输出必须一致"
$LEAN --run lean0.lean lean0.lean fib.lean > build/fibX.c
$CC -w build/fibX.c -o build/fibX.o
$LEAN --run lean0.lean fib.lean > build/fibY.c
$CC -w build/fibY.c -o build/fibY.o
cmp build/fibX.c build/fibY.c
[ "$(./build/fibX.o)" = "$(./build/fibY.o)" ]

echo "全部通过：自举成立，fib 输出 $RESULT"
