#!/bin/bash
# lean0 效能基準：原生 stage2 與解釋執行兩條路徑
# 用法：
#   tools/bench.sh [N]         重複 N 次（預設 1）取最佳並印出
#   tools/bench.sh --check [N] 量測原生路徑並比對門檻（預設 N=3；CI 用）
#
# 門檻可由環境變數覆寫：
#   BENCH_MAX_FIB    stage2 編譯 fib 的上限秒數（預設 0.10）
#   BENCH_MAX_LEAN0  stage2 編譯 lean0 自身的上限秒數（設定時優先）
#   BENCH_US_PER_LINE 沒設 BENCH_MAX_LEAN0 時，上限 = lean0.lean 行數 × 這個微秒數（預設 60）
#     v2.8 訂的 0.60 秒是 6658 行時的值（約 90 µs／行）；lean0 越寫越長，固定秒數會誤判，
#     所以 v3.8 起改成按行數算，仍能抓到每行變慢約三成以上的退步
set -eu
cd "$(dirname "$0")/.."

MODE="${1:-}"
if [ "$MODE" = "--check" ]; then
  N="${2:-3}"
else
  N="${1:-1}"
fi
export TIMEFORMAT='%R'

BEST=""

bench() { # bench <label> <cmd...>
  local label="$1"; shift
  local best=""
  local t
  for _ in $(seq 1 "$N"); do
    t=$( { time "$@" > /dev/null 2>&1; } 2>&1 )
    if [ -z "$best" ] || python3 -c "import sys; sys.exit(0 if float('$t') < float('$best') else 1)"; then
      best="$t"
    fi
  done
  BEST="$best"
  printf '  %-40s %s 秒\n' "$label" "$best"
}

if [ "$MODE" = "--check" ]; then
  echo "[bench] --check：重複 $N 次，取最佳，比對門檻"
  MAX_FIB="${BENCH_MAX_FIB:-0.10}"
  LINES=$(wc -l < lean0.lean | tr -d ' ')
  MAX_LEAN0="${BENCH_MAX_LEAN0:-$(python3 -c "print(round($LINES * ${BENCH_US_PER_LINE:-60} / 1e6, 2))")}"
  echo "  lean0.lean ${LINES} 行，自我編譯門檻 ${MAX_LEAN0}s"
  fail=0
  bench "stage2（原生）編譯 fib" ./build/stage2 tests/fib.lean
  python3 -c "import sys; sys.exit(0 if float('$BEST') <= float('$MAX_FIB') else 1)" \
    || { echo "  ✗ fib 超過門檻 ${MAX_FIB}s（實測 ${BEST}s）"; fail=1; }
  bench "stage2（原生）編譯 lean0 自身" ./build/stage2 lean0.lean
  python3 -c "import sys; sys.exit(0 if float('$BEST') <= float('$MAX_LEAN0') else 1)" \
    || { echo "  ✗ lean0 自身超過門檻 ${MAX_LEAN0}s（實測 ${BEST}s）"; fail=1; }
  [ "$fail" = "0" ] || { echo "[bench] 效能門檻未通過"; exit 1; }
  echo "[bench] 效能門檻通過（fib ≤ ${MAX_FIB}s，lean0 ≤ ${MAX_LEAN0}s）"
  exit 0
fi

echo "[bench] 重複 $N 次，取最佳"
bench "stage2（原生）編譯 fib" ./build/stage2 tests/fib.lean
bench "stage2（原生）編譯 lean0 自身" ./build/stage2 lean0.lean
bench "解釋執行 lean0 編譯 fib" lean --run lean0.lean tests/fib.lean
bench "解釋執行 lean0 編譯 lean0 自身" lean --run lean0.lean lean0.lean
bench "完整 bootstrap（含 cc）" ./bootstrap.sh
