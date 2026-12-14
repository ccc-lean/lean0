# lean0：用 Lean 4 子集写的自举编译器

`lean0.lean` 同时是两样东西：

1. 合法的 Lean 4 程序，`lean --run lean0.lean <file>` 直接解释执行；
2. 子集编译器自己要编译的源码。`lean0` 把自己编译成 C，再用这个 C 编译出的程序去编译自己，结果必须与解释执行时逐字节相同。

依赖：Lean 4.36.0（`lean` 命令）与 C 编译器（`cc`，gcc/clang 均可）。不依赖 Mathlib。

## v0.2.1 变更（前端加固）

- 词法：块注释可嵌套；数字支持 `0x`、`0b`、`0o` 与 `_` 分隔；字符串新增 `\r`、`\0`。
- Unicode：接受 Unicode 标识符（如 `αβ`），并把 `≤ ≥ ≠ ∧ ∨ ¬ λ ⇒` 映射到既有 ASCII 运算符。
- 声明：顶层遇到 `import`、`theorem`、`lemma`、`example`、`abbrev`、`opaque`、`axiom`、`constant`、`variable`、`universe`、`set_option`、`attribute`、`export`、`noncomputable`、`unsafe` 时会跳过（parse-only）。
- 诊断（仅 `lean --run` 宿主）：`--version`、`--tokens`、`--parse`、`--ds`、`--stats`、`-o <file>`、`--help`。
- 测试：新增 `tests/lexer_features.lean`（1060）与 `tests/unicode.lean`（12）。

## v0.2.2 变更（字面量与编码）

- `«...»` 转义标识符，内容可含空白与符号。
- raw string：`r"..."`、`r#"..."#`（可多个 `#`），内容不处理反斜线转义。
- C 名称编码改为安全形式：非 `[A-Za-z0-9_]` 的字节编码为 `_xHH`，修正 Unicode 名称的切片问题。
- 验证多行 `let`（不写 `;`）与 `do`/`match` 续行。
- 测试：新增 `tests/raw_strings.lean`（53）与 `tests/layout_let.lean`（9）。

## v0.3 变更（表达式语法扩展）

- lambda 支持带类型 binder：`fun (x : Nat) (y : Nat) => ...`。
- `@f` 显式应用（当前没有隐式参数，等价于 `f`）。
- `if let pat := e then a else b`，降阶为 `match`。
- `have x : T := v; body` 与匿名 `have : T := v; body`（绑定 `this`）。
- `show T from e`。
- 测试：新增 `tests/syntax_v3.lean`（52）。

## v0.3.1 变更（where 与常量模式）

- `where` 子句：主定义后的局部定义会被解析成顶层定义（例如 `def f ... := g x where g ... := ...`）。
- Nat 常量模式：`match n with | 0 => ... | 1 => ... | _ => ...` 降阶为 `==` 的 if 链；`| k => ...` 绑定 `k`。
- 测试：新增 `tests/where.lean`（8）与 `tests/nat_patterns.lean`（68）。

## v0.3.2 变更（类型标注与具名条件）

- `let` 支持类型标注：`let x : Nat := 5`。
- `do` 内 `let mut` 支持类型标注：`let mut x : Nat := 0`。
- 具名条件：`if h : c then a else b`、`match h : e with ...`（名字本身目前不参与运算）。
- 测试：新增 `tests/typed_let.lean`（27）与 `tests/io_typed_mut.lean`（输出 4）。

## v0.3.3 变更（字符串转义）

- 字符串转义新增 `\xHH`（2 位十六进制码点）与 `\uHHHH`（4 位十六进制码点），均按 Unicode 码点编码为 UTF-8（与真 Lean 一致，如 `"\xFF"` 是 `ÿ` 而非原始字节）。
- 新内建 `utf8Str : Nat → String`：宿主端 `String.singleton (Char.ofNat n)`，C 端 `rt_utf8Str` 编码 UTF-8。
- 测试：新增 `tests/escapes.lean`（11）。

## v0.3.4 变更（字符串插值）

- 支持 `s!"..."` 字符串插值：`{expr}` 段经 `toString`（目前仅 Nat）转成字符串后用 `++` 串接；`\{` 表示字面 `{`。
- 限制：插值表达式内不能包含未转义的 `"`、`{`、`}`；仅支持 Nat 表达式。
- 测试：新增 `tests/interp.lean`（1）与 `tests/io_interp.lean`。

## v0.3.5 变更（多 scrutinee match）

- 支持 `match a, b with | p1, p2 => ... | _, _ => ...`：降阶为嵌套 match，按第一个 pattern 分组；同组不同 binder 名按位置改名统一。
- 常量/通配分组生成 `==` 的 if 链，构造子分组生成 switch。
- 限制：pattern 仍不可嵌套（如 `some (some x)`）；同组改名不处理 let/lambda 遮蔽。
- 测试：新增 `tests/match_multi.lean`（127）。

## v0.3.6 变更（List 迭代）

- 支持 `for x in xs do ...`（xs 为 List）：降阶为递归辅助函数，对串列做 match 递归；`for i in [a:b] do`（range）不受影响（以 `[` 内深度 0 是否有 `:` 判别）。
- 诊断新增 `--ds`：打印降阶（desugar）后的声明列表。
- 测试：新增 `tests/for_list.lean`（10）与 `tests/io_for_list.lean`。

## v0.3.7 变更（prelude 基础函数库）

- prelude 新增以子集本身实现的常用函数（编译器自动前置，无需 import）：
  - `List.length`、`List.append`、`List.map`、`List.foldl`、`List.reverse`
  - `Option.map`、`Option.isSome`、`Option.isNone`、`Option.getD`
- 泛型函数（类型变量 `a`/`b`）与 lambda 参数均可用于 prelude 与用户代码。
- 测试：新增 `tests/prelude_list.lean`（63）与 `tests/prelude_option.lean`（61）。

## v0.3.8 变更（prelude 扩充：String 与 Nat）

- 新增 `String.length`（字符数，非字节数）、`String.drop`、`String.take`（按字符，含 UTF-8 边界处理 `utf8Seek`/`utf8Count`）、`String.push`、`String.startsWith`。
- 新增 `Nat.min`、`Nat.max`、`Nat.pow`、`Nat.gcd`。
- 测试：新增 `tests/prelude_string.lean`（511）与 `tests/prelude_nat.lean`（31）。

## v0.3.9 变更（prelude 扩充：List 高阶函数）

- 新增 `List.filter`、`List.take`、`List.drop`、`List.foldr`、`List.all`（list 在前）、`List.any`（list 在前）、`List.isEmpty`、`List.headD`、`List.sum`。
- 测试：新增 `tests/prelude_list2.lean`（2047）。

## v0.3.10 变更（IO API 扩充）

- 新增 `IO.print`、`IO.eprint`、`IO.eprintln`（输出到 stderr）与 `IO.FS.readFile`（读整个文件为字符串）。
- 测试：新增 `tests/io_print.lean`、`tests/io_read.lean`（读 `tests/data_io.txt`）。

## v0.3.11 变更（CLI 改良）

- 新增 `--help`、`--stats`（token/decl 计数输出到 stderr）与 `-o <file>`（C 输出写入文件）。
- 无参数时打印帮助信息。

## 文件與範例

- `doc/lang.md`：子集語言參考（詞法、宣告、運算式、prelude、限制）。
- `examples/`：`fizzbuzz.lean`（do/for/字串）、`bst.lean`（inductive/match/高階函式）、`fib.lean`（遞迴）。執行方式：
  ```sh
  ./build/stage2 examples/bst.lean > /tmp/bst.c && cc -w /tmp/bst.c -o /tmp/bst && /tmp/bst
  ```

## CI

- `tools/ci.sh`：本地 CI——完整自舉（預設 `FULL=1` 與真 Lean 差異比對，`--fast` 用黃金檔）+ lake0 範例建置/測試 + 效能門檻。
- GitHub Actions：`.github/workflows/ci.yml`（安裝 Lean 4.36.0 後執行 `tools/ci.sh`）。

## lake0：最小建置工具（v0.2 起）

`tools/lake0` 是 lean0 專案的最小建置工具（`lake` 的子集近似）：

- `lake0 new <name>`：建立 `lakefile.toml`、`src/Util.lean`、`src/Main.lean` 与
  `tests/Smoke.lean`（含黄金檔）骨架。
- `lake0 build`：读取 `lakefile.toml`（字段 `name`、`src`、`main`、`deps`），
  从主模块沿 `import` 拓扑排序（依赖在前、循环 import 报错、缺模块报错），
  做跨模块顶层重名检查。**分档编译（v2.0）**：每模块先产介面
  `build/<mod>.i0`（`LEAN0_OPTS=--interface`）、再产物件 `build/<mod>.c`
  （`--module` + 依赖 `.i0`）；prelude 只出一次 `build/prelude.c`
  （`--prelude`）；最后 `cc -O2` 一次链接为 `build/<name>`。
- `lake0 build --concat`：保留旧的单档串接路径（剥离 `import` 行后整包编译），
  用于问题二分；`lake0 test --concat` 同。
- `deps = ["../lib"]`：路径依赖；`import` 会先查本专案 `src/`，再依序查依赖的
  `src/`（示例见 `examples/multi` → `examples/lib` 的 `Lib.triple`）。
- 增量快取：分档模式以「该模块源码 + 依赖 `.i0` 累积内容 + 编译器 cksum」
  为每模块键，改一个模块只重编它与其下游；链接键另计。
- `lake0 test`：编译并执行 `tests/*.lean`，有 `tests/expected/<name>.out` 时逐字比对。
- `lake0 run`：build 后执行；`lake0 clean`：清除 `build/`。
- 范例见 `examples/demo`（`../../tools/lake0 run` 与 `../../tools/lake0 test`）。
- 編譯器位置可用 `LEAN0_HOME` 指定（預設以腳本位置推算，需先 `./bootstrap.sh`）。

## 编译速度

- 原生编译器（stage2）编译 fib：约 7 毫秒；编译 lean0 自身：约 0.67 秒。
- 解释执行 lean0（`lean --run lean0.lean ...`）编译 fib：约 2.0 秒，编译 lean0 自身约 17 秒（解释器的开销）。
- `./bootstrap.sh`（默认）：约 44 秒。解释执行只用于必需的检查（种子、与原生一致性），其余全部用原生 stage2。
- 基准测量：`tools/bench.sh [N]`（重复 N 次取最佳，v0.4.0 起提供）。
- 效能门槛（v1.7）：`tools/bench.sh --check` 以预算把关——stage2 编译 fib ≤ 0.10 秒、编译 lean0 ≤ 1.50 秒（可用 `BENCH_MAX_FIB`/`BENCH_MAX_LEAN0` 覆写）；`tools/ci.sh` 会执行。
- `FULL=1 ./bootstrap.sh`：额外用真正的 Lean 做即时比对，并更新黄金檔 `tests/expected/`。

## 内存统计（v1.5）

- 生成的程式支援环境变量 `LEAN0_MEM=1`：结束时在 stderr 印出
  `[lean0-mem] total=<累计配置位元组> chunks=<arena 区块数>`，用于观察配置量。
  ```sh
  LEAN0_MEM=1 ./build/stage2 fib.lean > /dev/null      # 约 5.8 MB / 2 区块
  LEAN0_MEM=1 ./build/stage2 lean0.lean > /dev/null    # 约 589 MB / 141 区块
  ```
- arena 区块原先以 4 MiB 起跳并按 2 的幂次成长；区块满后换新，旧区块保留
  （既存指标仍有效），程式结束由作业系统一次回收。`bootstrap.sh` 的 [3b] 步骤
  会验证 fib 与编译 lean0 都输出统计。
- v1.7 起 codegen 以 `strConcat`（O(总长) 拼接）组合各段输出，编译 lean0 的
  累计配置量由 v1.5 的约 696 MB 降至约 589 MB，峰值 RSS 约 354 MB。

## 文件

| 文件 | 说明 |
|---|---|
| `lean0.lean` | 编译器（子集部分）+ Lean 专用宿主驱动 `main` |
| `fib.lean` | 测试程序，斐波那契，结果 6765 |
| `bootstrap.sh` | 一键自举与校验脚本 |
| `tests/` | 测试程序：`shape.lean`（inductive + match，32）、`lang_features.lean`（let、比较与逻辑运算、块注释、section/属性/private，2287）、`lists_chars.lean`（List、Option、`::`、字符，165）、`closures.lean`（lambda、闭包、遮蔽，59）、`classes.lean`（类型类，35）、`donotation.lean`（纯 do，1018）、`layout.lean`（多行 do 与续行，1029）、`io_hello.lean`（IO 输出，逐字节比较）、`io_loops.lean`（for 与可变变量，逐字节比较）、`io_while.lean`（while 与多个可变变量）、`dict.lean`（带约束的多态函数，38）、`lexer_features.lean`（嵌套注释、进制字面量、Unicode 运算符，1060）、`unicode.lean`（Unicode 标识符，12）、`raw_strings.lean`（raw string 与 `«»`，53）、`layout_let.lean`（多行 let，9）、`syntax_v3.lean`（typed lambda、`@`、`if let`、`have`/`show`，52）、`where.lean`（where 子句，8）、`nat_patterns.lean`（Nat 常量模式，68）、`typed_let.lean`（类型标注 let、具名 if/match，27）、`io_typed_mut.lean`（类型标注 let mut）、`escapes.lean`（`\xHH`/`\uHHHH` 转义，11）、`interp.lean`（字符串插值，1）、`io_interp.lean`（插值输出）、`match_multi.lean`（多 scrutinee match，127）、`for_list.lean`（List 迭代，10）、`io_for_list.lean`（List 迭代输出）、`prelude_list.lean`（List 函数库，63）、`prelude_option.lean`（Option 函数库，61）、`prelude_string.lean`（String 函数库，511）、`prelude_nat.lean`（Nat 函数库，31）、`prelude_list2.lean`（List 高阶函数，2047）、`io_print.lean`/`io_read.lean`（IO API）、`nested_patterns.lean`（嵌套模式，300）、`namespace1.lean`（命名空间，18）、`namespace2.lean`（open/遮蔽/嵌套，143）、`bigint.lean`（List 数字算法，127）、`bignum.lean`（原生大数 Nat，255）、`prelude_string2.lean`（String 字符级函数，2047）。
| `unit/` | 类型解析与签名的查看工具；`unit/neg/` 是必须被拒绝的类型错误程序 |每个都会与真正的 Lean 结果比较 |

运行：

```bash
./bootstrap.sh          # 约 7 秒，全部通过会输出 "全部通过"
```

诊断（仅解释执行模式）：

```bash
lean --run lean0.lean --version
lean --run lean0.lean --tokens tests/fib.lean
lean --run lean0.lean --parse tests/fib.lean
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

## 类型检查

- 类型语法：`Nat`、`List Nat`、`Option (List Nat)`、`Nat → Nat` / `Nat -> Nat`、类型变量（小写）。`Char` 当作 `Nat`。
- 声明：参数与返回值类型保存在 `funcD` 中；构造子与结构体字段的类型保存在 `CL`/`structD` 中；归纳类型可以带参数，如 `inductive List (a : Type) where ...`。
- 检查器（统一化 + Hindley–Milner 风格的推导，替换表用函数式实现）：
  - 内建函数签名：`natEq strEq strLen strByte strSub natToStr byteStr Char.toNat Char.ofNat`。
  - `if` 的条件必须是 `Bool`；`== !=` 两边类型必须一致；`+ - * / %` 与比较运算符要求 `Nat`；`&& ||` 要求 `Bool`；`++` 要求 `String`。
  - 构造子、模式（包括变量模式）、lambda、`let`、字段访问 `x.f`（x 的类型需要已知）都会检查。
  - 错误时编译输出 `#error ...`，C 编译会失败。
- 测试：`tests/*.lean` 全部通过检查；`unit/neg/*.lean` 是必须被拒绝的程序，bootstrap 第 6 步要求 lean0 与真正的 Lean 同时拒绝。
- 工具：`unit/types_parse.lean`、`unit/types_sig.lean`、`unit/types_decl.lean` 可以直接查看解析与签名结果。
- 类型类（单参数，monomorphic 实例）：
  - 声明：`class C (a : Type) where m : a → Nat`；实例：`instance : C Nat where m n := ...`（实例方法可以带参数，类型由类的签名代入）。
  - 实例展开为普通函数 `i_<类>_<类型>_<方法>`；调用处的约束在函数检查完后由最终替换表解出，再改写 AST 把方法名换成实例函数名。
  - 限制：约束的类型必须在该函数内确定（具体类型）；带约束的多态函数（需要字典参数）会报错；方法名不能被局部变量遮蔽；类名与方法名不带命名空间（用 `open C` 让真正的 Lean 也能使用）。

## do 记号（纯 do）

- 支持 Option 与 Id 两种单子：`do` 块中的语句用 `;` 分隔（没有依赖换行的布局），语句有 `let x ← e`、`let x := e`、`return e` 与表达式。
- 展开发生在检查之前：函数返回类型是 `Option T` 时，`←` 变成对 `some`/`none` 的模式匹配，`return e` 变成 `some e`；否则（Id）`←` 当作 `let`，`return e` 变成 `e`。
- 纯 `do` 在真正的 Lean 中写作 `Id.run do`，lean0 把 `Id.run` 直接略过。
- 测试：`tests/donotation.lean`（结果 1018）；`unit/neg/do_bind_nat.lean` 必须被拒绝。
- 布局（依赖欄位）：词法记录每个 token 的欄位与"是否为行首"。`do` 块的语句以第一个语句的欄位为基准：行首且欄位等于基准的 token 开始新语句；欄位更小的行首 token 结束整个块；欄位更大的行是续行。语句之间也可以用 `;`。
- 限制：没有 IO 的 `do`、没有 `for`/`while`/`mut`。布局只在 `do` 块内生效；顶层声明仍靠关键字分隔。

## IO 与 main

- `IO T` 在类型层面等同于 `T`：IO 是急切求值的，副作用在求值时发生，`do` 语句的顺序就是 C 语句的顺序。因此 IO 的 `do` 直接使用 Id 的展开规则。
- 内建：`IO.println : String → Unit`、`toString : Nat → String`、`pure : a → a`。
- `def main : IO Unit` 时程序执行但不打印返回值；`def main : Nat` 时打印数值。
- 测试：`tests/io_hello.lean` 的完整输出与真正的 Lean（`lean --run`）逐字节一致（bootstrap 第 5b 步）。
- 限制：没有 `for`/`while`/`mut`，没有 `IO` 的错误处理，没有读取输入。

## 可变变量与 for 循环

- `let mut x := e`；`x := e` 重新赋值（直线代码中等价于重新绑定）。
- mut 检查：`x := e` 的 `x` 必须是 `let mut` 声明的变量（循环体可以赋值外层的 mut 变量；循环变量与 `let` 遮蔽后的变量不可赋值）。违反时输出 `#error`。测试：`unit/neg/assign_not_mut.lean`。
- `for i in [a:b] do <块>`：展开成递归的顶层函数 `<函数名>_for_<i>_<可变变量>`。循环结束后可变变量被重新绑定为循环的返回值。
- 测试：`tests/io_loops.lean`（输出 45、6，与真正的 Lean 逐字节一致）。
- `while 条件 do <块>`：同样展开成递归函数（`<函数名>_while_<可变变量>`）。
- 多个可变变量：循环返回一个生成的结构体 `<循环名>_st.mk(...)`，循环结束后用模式匹配重新绑定。
- 循环作为块的最后一条语句时，值是 `Unit`。
- 限制：
  - 循环体中的重新赋值只能是循环体的顶层语句（不能放在 `if` 里）；
  - 同一函数中两个循环若循环变量与可变变量都相同，生成的函数会重名；
  - 循环是递归实现：用默认优化编译时，约 10 万次迭代以内没问题，更长的循环请用 `cc -O2`（gcc/clang 会把尾递归优化成循环，已验证 100 万次）；

## 带约束的多态函数（字典传递）

- `def f [C a] (x : a) : R`：约束变成一个额外的参数 `_dict_C_a`，类型 `#C a`，调用者不需要传递。
- 每个实例 `instance : C T` 生成一个字典标签（`dict_C_T`，值为程序中的位置 + 1）。调用 `f` 时，检查器记录约束，解出具体类型后由改写阶段插入标签。
- 在多态函数内部调用类的方法时，生成分派函数 `disp_C_m(d, args)`，按字典的标签选择实例。
- 限制：约束只能是 `[C a]` 形式（单参数类、类型变量）；没有隐式的 `{α : Type}`；字典参数必须在普通参数之前。

## 子集语法

- 声明：`inductive T where | C (x : A) ... deriving Inhabited`、`structure S where f : A ... deriving Inhabited`、`def f (a b : A) (c : B) : R := e`（多名字 binder、多 token 的类型都能跳过）、`where` 子句、`partial def`、`mutual ... end`、`section`/`end`、`namespace`/`open`（只跳过）、`private`/`protected`、属性 `@[...]`、`#eval ...`（跳过）。另外 `import`、`theorem`、`lemma`、`example`、`abbrev`、`opaque`、`axiom`、`constant`、`variable`、`universe`、`set_option`、`attribute`、`export`、`noncomputable`、`unsafe` 顶层也会跳过（parse-only）。
- 注释：`-- 行注释` 与可嵌套的 `/- 块注释 -/`。
- 标识符：ASCII 与 UTF-8 Unicode（如 `αβ`）、`«...»` 转义标识符；生成 C 时非安全字节会编码成 `_xHH`。
- 表达式：Nat（十进制、`0x`、`0b`、`0o`、`_` 分隔）与字符串字面量（支持 `\n \t \r \0 \" \\ \xHH \uHHHH`，以及 raw string `r"..."`/`r#"..."#`、插值 `s!"...{expr}..."`）、`true`/`false`（视为 1/0）、变量、函数调用（参数是原子表达式，复合表达式需要括号）、构造子 `T.C a b`、结构体字段 `x.f`、`if c then a else b`、`if h : c then a else b`、`if let pat := e then a else b`、`match e with | T.C x y => ... | _ => ...`（也支持 Nat 常量模式 `| 0 => ...`、具名 `match h : e with`、多 scrutinee `match a, b with | 0, 0 => ...`）、前缀 `!`、`@f`、`have`/`show`。
- Unicode 运算符：`≤ ≥ ≠ ∧ ∨ ¬ λ ⇒` 会映射成 `<= >= != && || ! fun =>`。
- `let x := v` 或 `let x : T := v; body`：可用 `;` 分隔，也可直接换行接续（v0.2.2 起验证多行 `let`）。可以嵌套。`have x : T := v; body` 与 `show T from e` 亦可用于 term。`let x := x + 1; ...` 的右侧指向外层的 `x`，与 Lean 一致。
- 二元运算符（优先级从低到高）：`||`、`&&`、`== != < > <= >=`、`++ + -`、`* / %`。`== != <` 等在 C 中直接比较数值（适用于 Nat 与 Bool），字符串比较请用内建的 `strEq`。
- 内建函数（由 C 运行时提供）：`natEq strEq strLen strByte strSub natToStr byteStr utf8Str`。
- 列表与 Option：`[a, b]`、`[]`、`x :: xs`、`some x`、`none`，以及对应的模式（`[]`、`[a, b]`、`x :: xs`、`some x`、`none`，可嵌套）。它们由编译器前置的 prelude 定义（`inductive List`、`inductive Option`），是普通的构造子，所以它们与用户自定义的 inductive 走同样的代码路径。prelude 亦提供 `List.length/append/map/foldl/foldr/filter/take/drop/all/any/isEmpty/headD/sum/reverse`、`Option.map/isSome/isNone/getD`、`String.length/drop/take/push/startsWith/toList/foldl/map/splitOn/join/intercalate/isEmpty/endsWith/isPrefixOf/toUpper/toLower/capitalize`（字符级、UTF-8 感知）与 `Nat.min/max/pow/gcd`。
- 字符字面量 `'a'`、`'\n'`（仅 ASCII），表示为 Nat 码点；`Char.toNat`/`Char.ofNat` 为恒等。
- `==`/`!=` 对字符串（字面量、`++`、`strSub`/`natToStr`/`byteStr` 的结果）使用字符串比较；其余情况按数值比较。
- 入口约定：若程序定义了 `def main : Nat`，生成的 C 打印它的值；若定义了 `compile : String → String`，生成的 C 读取最后一个参数指定的文件，调用 `compile`，把结果打印出来。
- `fun x y => e` 或 `fun (x : T) (y : U) => e`（lambda）：闭包捕获所有可见的局部变量。若 lambda 主体跨行，建议用括号包住主体，避免下一行被当成额外参数。调用闭包时参数个数必须与 lambda 的形参个数相同（不做柯里化的部分应用）；全局函数可以多给参数，多出的参数会对返回的闭包调用（如 `addN 10 5`）。全局函数本身不能当作值传递（需要包成 lambda）。
- `def main (参数列表)` 之后的内容不属于子集（这里是 Lean 的 IO 驱动），编译器遇到就停止。

## 子集的约束（写 lean0.lean 时必须遵守）

- 没有 `do`（驱动除外）、`Array`、Int、类型类、多态的实例解析（类型只用于跳过）。
- 没有依靠换行的 `let`（必须用 `;`）。
- 类型只用于跳过，不做检查。所有值在 C 中都是 `V`（`intptr_t`），因此类型错误只会在运行时或 C 编译阶段暴露。
- 嵌套的 `match` 必须加括号。
- 结构体字段名在整个程序里必须唯一（字段访问靠名字查找）。
- 字符串字面量只能是 ASCII；注释可以是中文。
- 递归必须是尾递归或深度较小的递归。解释器对互递归尾调用处理不佳，所以词法器写成了单个自递归函数 `lexAt`。
- 同名的局部变量遮蔽顶层定义已修复：局部变量优先于全局名（靠作用域追踪）。
- 字符串的 `==` 是启发式判断（看表达式形状），不是类型推导；例如两个字符串变量相比，仍会按数值比较。

## 实现要点

- 词法分析：`lexAt` 是一个累加器式的自递归函数，结果反转后得到 `TL`（token 链表）。
- 语法分析：Pratt 风格的优先级爬升；错误时把剩余 token 置为 `TL.nil`，上层据此报告 `#error syntax error`。
- 代码生成：每个值都是 `V`（`intptr_t`）。构造子在堆上分配 `Node { long tag; V f[]; }`。`match` 生成 GNU 语句表达式 `({ ... })` 加 `switch`。`match` 的嵌套深度用来生成不重名的 `_s<d>`、`_r<d>`。
- 运行时（prelude）是一段多行字符串字面量，编译器把它原样输出到每个生成的 C 文件的开头。Lean 侧的内建函数与它的 C 实现语义一致（如 Nat 减法截断、除以零为 0）。
- 堆上对象（`Str`／`Node`／`Big`）由 arena 配置器 `rt_alloc` 提供：16-byte 对齐、以 4 MiB 起跳的区塊、位移式配置；不逐个释放，程式結束由作业系统回收。

## 已知限制

- 错误信息较弱：`#error` 附带位置与原因（如「类型不匹配」「没有字段」），
  但不如真 Lean 详细；语法错误统一为 `#error syntax error`。
- 类型为简单单态推断：无依值类型、无宇宙、无证明（完整差异见 `doc/lang.md` §5/§6）。
- 部分应用不支持；全局函数不能当值传递（须包 lambda）。
- arena 不逐个回收，短命暂存直到程式结束才释放，长跑回圈仍会成长（v1.5 已知取舍，RC 延后）。
- 解释执行 lean0 需要解释器有足够的栈；大文件的词法分析依赖尾递归优化。
- 编译管线（v2.1）：纯式内联、非纯式降为语句（`while`/`switch`/`continue`），自尾递回转循环，闭包调用按 arity 走 `rt_ap0..3`；`doc/lang.md` §8。
- 分档编译（v2.0）：跨模块顶层重名仍不允许（`lake0` 建置期拒绝）；
  跨模块 typeclass/字典不支援（链接期未定义符号，loud failure）。
- 版本冻结：v1.9 仅收 bug 修复；v2.0 起走 `doc/roadmap2.x.md`；语法覆盖矩阵见 `doc/lang.md` §6。

## 怎样确认它确实是自举的

`bootstrap.sh` 中的三个 `cmp` 分别检查：解释执行版与 stage1 的输出相同；stage1 编译 lean0 得到的 C 与解释执行版相同；stage2 编译 lean0 得到的 C 与 stage1 相同（不动点）。这说明编译器能够编译自己，并且编译结果是稳定的。
