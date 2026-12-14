#!/usr/bin/env python3
"""由 runtime/prelude.c 產生 lean0.lean 中的 `def prelude : String := ...`。

runtime/prelude.c 是 C runtime 的唯一來源；lean0.lean 內的字串是生成物。
用法：
  tools/genprelude.py          重寫 lean0.lean 的 prelude 定義
  tools/genprelude.py --check  只檢查兩者是否同步（不同步時以非零結束）
生成時去掉 /* ... */ 註解與空行，每一行 C 對應一個 Lean 字串片段。
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "runtime", "prelude.c")
DST = os.path.join(ROOT, "lean0.lean")
START = "def prelude : String := "
END = "\ndef genProgram (ds : DL)"


def lean_lit(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n") + '"'


def render(c):
    c = re.sub(r"/\*.*?\*/", "", c, flags=re.S)
    lines = [l.rstrip() for l in c.split("\n")]
    lines = [l for l in lines if l.strip()]
    parts = [lean_lit(l + "\n") for l in lines]
    return START + " ++\n".join(parts) + "\n"


def main():
    with open(SRC, encoding="utf-8") as f:
        new_def = render(f.read())
    with open(DST, encoding="utf-8") as f:
        lean = f.read()
    i = lean.index(START)
    j = lean.index(END, i)
    cur = lean[i:j]
    if "--check" in sys.argv[1:]:
        if cur != new_def:
            print("genprelude: lean0.lean 的 prelude 與 runtime/prelude.c 不同步（請執行 tools/genprelude.py）")
            sys.exit(1)
        print("genprelude: 同步")
        return
    if cur != new_def:
        with open(DST, "w", encoding="utf-8") as f:
            f.write(lean[:i] + new_def + lean[j:])
        print("genprelude: 已更新 lean0.lean")
    else:
        print("genprelude: 無變更")


if __name__ == "__main__":
    main()
