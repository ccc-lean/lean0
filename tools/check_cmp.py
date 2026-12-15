#!/usr/bin/env python3
# 逐條比對 #check 的輸出：每條訊息從第 0 欄開始，續行以空白縮排（Lean 與 lean0 都一樣）。
# 用法：check_cmp.py 預期檔 實際檔 [差異輸出檔]；印出「相同數 總數」。
import sys
def entries(p):
    es = []
    for l in open(p, encoding='utf-8'):
        l = l.rstrip('\n')
        if l.startswith(' ') and es: es[-1] += '\n' + l
        else: es.append(l)
    return es
exp, got = entries(sys.argv[1]), entries(sys.argv[2])
ok = 0; bad = []
for i, e in enumerate(exp):
    g = got[i] if i < len(got) else '<沒有輸出>'
    if e == g: ok += 1
    else: bad.append((i + 1, e, g))
if len(sys.argv) > 3:
    with open(sys.argv[3], 'w', encoding='utf-8') as f:
        for i, e, g in bad: f.write(f'## 第 {i} 條\nLean:  {e}\nlean0: {g}\n')
print(ok, len(exp))
