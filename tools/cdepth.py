#!/usr/bin/env python3
"""檢查產生的 C 檔括號巢狀深度（() [] {} 合計，不算字串與字元字面值裡的）。
Apple clang 預設上限 256 層（-fbracket-depth），超過就編不過；lean0 的 codegen 要保持在門檻以下。
用法：tools/cdepth.py [--max N] file.c ...   超過門檻時印出位置並以 1 結束。"""
import sys

def max_depth(path):
    best = (0, 0)
    depth = 0
    with open(path, 'rb') as f:
        data = f.read().decode('utf-8', 'replace')
    line = 1
    i, n = 0, len(data)
    while i < n:
        c = data[i]
        if c == '\n':
            line += 1
        elif c == '"' or c == "'":
            q = c
            i += 1
            while i < n and data[i] != q:
                if data[i] == '\\':
                    i += 1
                elif data[i] == '\n':
                    line += 1
                i += 1
        elif c in '([{':
            depth += 1
            if depth > best[0]:
                best = (depth, line)
        elif c in ')]}':
            depth -= 1
        i += 1
    return best

def main(argv):
    limit = 200
    if len(argv) > 1 and argv[1] == '--max':
        limit = int(argv[2])
        argv = argv[2:]
    bad = 0
    for path in argv[1:]:
        d, ln = max_depth(path)
        if d > limit:
            print(f"{path}:{ln}: 括號巢狀 {d} 層，超過門檻 {limit}")
            bad = 1
    return bad

if __name__ == '__main__':
    sys.exit(main(sys.argv))
