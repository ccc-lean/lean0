# lean0：用 Lean 4 子集写的自举编译器

`lean0.lean` 同时是两样东西：

1. 合法的 Lean 4 程序，`lean --run lean0.lean <file>` 直接解释执行；
2. 子集编译器自己要编译的源码。`lean0` 把自己编译成 C，再用这个 C 编译出的程序去编译自己，结果必须与解释执行时逐字节相同。

依赖：Lean 4.12.0（`lean` 命令）与 C 编译器（`cc`，gcc/clang 均可）。不依赖 Mathlib。

## 文件

| 文件 | 说明 |
|---|---|
| `lean0.lean` | 编译器（子集部分）+ Lean 专用宿主驱动 `main` |
| `fib.lean` | 测试程序，斐波那契，结果 6765 |
| `bootstrap.sh` | 一键自举与校验脚本 |
| `tests/` | 额外测试程序（`shape.lean`：inductive + match，结果 32） |

运行：

```bash
./bootstrap.sh          # 约 7 秒，全部通过会输出 "全部通过"
```

## 你指定的命令

```bash
lean --run lean0.lean lean0.lean fib.lean > fib.c; cc fib.c -o fib && ./fib
lean --run lean0.lean fib.lean > fib.c; cc fib.c -o fib && ./fib
```

两条命令的输出（C 代码与运行结果）完全相同，`bootstrap.sh` 的第 4 步会检查。

驱动程序取**最后一个参数**作为输入文件，前面的参数（例如第一个 `lean0.lean`）被忽略。这是为了让上面两种形式都能用。

## 自举流程

```
lean --run lean0.lean lean0.lean > stage1.c     # 阶段0：解释执行 lean0 编译自身
cc stage1.c -o stage1
./stage1 lean0.lean > stage2.c                  # 阶段1：stage1 编译 lean0
cmp stage1.c stage2.c                           # 两者必须相同
cc stage2.c -o stage2
./stage2 lean0.lean > stage3.c                  # 阶段2：不动点
cmp stage2.c stage3.c
```

## 子集语法

- 声明：`inductive T where | C (x : A) ... deriving Inhabited`、`structure S where f : A ... deriving Inhabited`、`def f (x : A) ... : R := e`、`partial def`、`mutual ... end`（只是跳过关键字）。
- 类型只看名字，不做类型检查，所有值在 C 中都是同一种 `V`（`intptr_t`）。
- 表达式：Nat 与字符串字面量（支持 `\n \t \" \\`）、`true`/`false`（视为 1/0）、变量、函数调用（参数是原子表达式，需要括号包住复合表达式）、构造子 `T.C a b`、结构体字段 `x.f`、`if c then a else b`、`match e with | T.C x y => ... | _ => ...`、前缀 `!`。
- 二元运算符：`|| && < > ++ + - * / %`，优先级与 Lean 一致。
- 内建函数（由 C 运行时提供，Lean 侧有同名实现）：`natEq strEq strLen strByte strSub natToStr byteStr`。用 `natEq a b` 代替 Nat 的 `==`，用 `strEq` 代替字符串的 `==`，因为代码生成时没有类型信息。
- 入口约定：若程序定义了 `def main : Nat`，生成的 C 打印它的值；若定义了 `compile : String → String`，生成的 C 读取最后一个参数指定的文件，调用 `compile`，把结果打印出来。
- `def main (参数列表)` 之后的内容不属于子集（这里是 Lean 的 IO 驱动），编译器遇到就停止。

## 子集的约束（写 lean0.lean 时必须遵守）

- 没有 `let`、`fun`、`do`（驱动除外）、`List`、`Option`、类型参数、Char 字面量、`==`、`<=`、`>=`、`>`（已通过 `binPrec` 支持 `>`，但未用于 lean0 本身）。
- 嵌套的 `match` 必须加括号，否则 Lean 与子集的 arm 归属可能不同。
- 结构体字段名在整个程序里必须唯一（字段访问靠名字查找）。
- 字符串字面量只能是 ASCII（非 ASCII 字节在字符串中会被拆成错误的字节）。注释可以是中文。
- 递归必须是尾递归或深度较小的递归。解释器对互递归尾调用处理不佳，所以词法器写成了单个自递归函数 `lexAt`。

## 实现要点

- 词法分析：`lexAt` 是一个累加器式的自递归函数，结果反转后得到 `TL`（token 链表）。
- 语法分析：Pratt 风格的优先级爬升；错误时把剩余 token 置为 `TL.nil`，上层据此报告 `#error syntax error`。
- 代码生成：每个值都是 `V`（`intptr_t`）。构造子在堆上分配 `Node { long tag; V f[]; }`。`match` 生成 GNU 语句表达式 `({ ... })` 加 `switch`。`match` 的嵌套深度用来生成不重名的 `_s<d>`、`_r<d>`。
- 运行时（prelude）是一段多行字符串字面量，编译器把它原样输出到每个生成的 C 文件的开头。Lean 侧的内建函数与它的 C 实现语义一致（如 Nat 减法截断、除以零为 0）。

## 已知限制

- 错误信息很弱：未知名字会生成 `__undefined_xxx`，C 编译阶段会失败。语法错误会生成 `#error syntax error`。
- 没有类型检查，类型错误只会在运行时或生成的 C 中暴露。
- 没有闭包、高阶函数、多态与 `let`。
- 性能未优化：每次构造都 `malloc`，字符串拼接是复制，没有内存回收。
- 解释执行 lean0 需要解释器有足够的栈；大文件的词法分析依赖尾递归优化。

## 怎样确认它确实是自举的

`bootstrap.sh` 中的三个 `cmp` 分别检查：解释执行版与 stage1 的输出相同；stage1 编译 lean0 得到的 C 与解释执行版相同；stage2 编译 lean0 得到的 C 与 stage1 相同（不动点）。这说明编译器能够编译自己，并且编译结果是稳定的。
