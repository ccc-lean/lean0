#!/bin/bash
# lake0 v0.3（v2.9）git 依賴測試：在暫存目錄建立本地 git 套件，驗證
# 下載、遞迴依賴、subDir、manifest 鎖定、重新下載仍用鎖定 commit、lake0 update 升級、錯誤訊息。
set -eu
L="$(cd "$(dirname "$0")" && pwd)/lake0"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
G="git -c user.email=ci@lean0 -c user.name=ci"
fail() { echo "  lake_git_test 失敗：$*" >&2; exit 1; }
# v2.10：建置失敗時把 lake0 的輸出印出來（macOS CI 原本靜默失敗，看不到原因）
run() { local log; log=$(mktemp); if "$L" "$@" > "$log" 2>&1; then cat "$log"; rm -f "$log"; else echo "  lake_git_test：lake0 $* 失敗（目錄 ${PWD}）：" >&2; sed 's/^/    | /' "$log" >&2; rm -f "$log"; exit 1; fi; }

cd "$T"
mkdir -p base/src && ( cd base && git init -q -b main \
  && printf 'name = "base"\nsrc = "src"\n' > lakefile.toml \
  && echo 'def baseVal : Nat := 10' > src/Base.lean && git add -A && $G commit -qm b1 )
mkdir -p mathx/src && ( cd mathx && git init -q -b main \
  && printf 'name = "mathx"\n\n[[require]]\nname = "base"\ngit = "%s/base"\nrev = "main"\n' "$T" > lakefile.toml \
  && printf 'import Base\ndef sq (n : Nat) : Nat := n * n\n' > src/Mathx.lean && git add -A && $G commit -qm m1 && git tag v1 )
mkdir -p mono/pkgs/strx/src && ( cd mono && git init -q -b main \
  && printf 'name = "strx"\n' > pkgs/strx/lakefile.toml \
  && echo 'def shout (s : String) : String := s ++ "!"' > pkgs/strx/src/Strx.lean && git add -A && $G commit -qm s1 )
mkdir -p app/src app/tests/expected && cd app
cat > lakefile.toml <<TOML
name = "app"

[[require]]
name = "mathx"
git = "$T/mathx"
rev = "v1"

[[require]]
name = "strx"
git = "$T/mono"
subDir = "pkgs/strx"
TOML
printf 'import Mathx\nimport Strx\n\ndef main : IO Unit := do\n  IO.println (shout (toString (sq 12)))\n  IO.println (toString baseVal)\n' > src/Main.lean
printf 'import Mathx\n\ndef main : IO Unit := IO.println (toString (sq 3 + baseVal))\n' > tests/T.lean
echo 19 > tests/expected/T.out

run build > /dev/null
[ "$(./build/app)" = "$(printf '144!\n10')" ] || fail "首次建置輸出不符"
[ -f lake-manifest.json ] || fail "沒有產生 lake-manifest.json"
[ "$(grep -c '"type": "git"' lake-manifest.json)" = 3 ] || fail "manifest 應有 3 個 git 套件"
grep -q '"inputRev": "v1"' lake-manifest.json || fail "manifest 沒有記 inputRev"
"$L" test > /dev/null || fail "lake0 test 失敗"

( cd "$T/base" && echo 'def baseVal : Nat := 20' > src/Base.lean && $G commit -qam b2 )
run build > /dev/null
[ "$(./build/app | tail -1)" = 10 ] || fail "上游更新後沒有維持鎖定的 commit"
rm -rf .lake build
run build > /dev/null
[ "$(./build/app | tail -1)" = 10 ] || fail "重新下載後沒有用鎖定的 commit"
run update > /dev/null
run build > /dev/null
[ "$(./build/app | tail -1)" = 20 ] || fail "lake0 update 後沒有升級"
run build | grep -q 快取命中 || fail "未變更時沒有命中快取"

cd "$T" && mkdir -p bad/src && cd bad && echo 'def main : IO Unit := IO.println "x"' > src/Main.lean
printf 'name = "bad"\n\n[[require]]\nname = "base"\ngit = "%s/base"\nrev = "nope"\n' "$T" > lakefile.toml
"$L" build > out.txt 2>&1 && fail "不存在的 rev 應該失敗"
grep -q '找不到 rev' out.txt || fail "不存在的 rev 錯誤訊息不符"
printf 'name = "bad"\n\n[[require]]\nname = "wrong"\npath = "../base"\n' > lakefile.toml
"$L" build > out.txt 2>&1 && fail "名稱不符應該失敗"
grep -q '依賴名稱不符' out.txt || fail "名稱不符錯誤訊息不符"
echo "  git 依賴：下載、遞迴依賴、subDir、manifest 鎖定、重新下載、lake0 update、錯誤訊息"
