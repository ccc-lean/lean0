#!/bin/bash
# lean0 效能基準：原生 stage2 與解釋執行兩條路徑
# 用法：tools/bench.sh [N]   （N 為重複次數，預設 1，取最佳值）
set -eu
cd "$(dirname "$0")/.."
N=${1:-1}
export TIMEFORMAT='%R'

bench() {
  local label="$1"; shift
  local best=""
  for i in $(seq 1 "$N"); do
    t=$( { time "$@" > /dev/null 2>&1; } 2>&1 )
    if [ -z "$best" ] || python3 -c "import sys; sys.exit(0 if float('$t') < float('$best') else 1)"; then
      best="$t"
    fi
  done
  printf '  %-40s %s 秒\n' "$label" "$best"
}

echo "[bench] 重複 $N 次，取最佳"
bench "stage2（原生）編譯 fib" ./build/stage2 tests/fib.lean
bench "stage2（原生）編譯 lean0 自身" ./build/stage2 lean0.lean
bench "解釋執行 lean0 編譯 fib" lean --run lean0.lean tests/fib.lean
bench "解釋執行 lean0 編譯 lean0 自身" lean --run lean0.lean lean0.lean
bench "完整 bootstrap（含 cc）" ./bootstrap.sh
