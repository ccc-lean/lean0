# lean0：用 Lean 4 子集写的自举编译器

`lean0.lean` 同时是两样东西：

1. 合法的 Lean 4 程序，`lean --run lean0.lean <file>` 直接解释执行；
2. 子集编译器自己要编译的源码。`lean0` 把自己编译成 C，再用这个 C 编译出的程序去编译自己，结果必须与解释执行时逐字节相同。

依赖：Lean 4.36.0（`lean` 命令；仓库里的 `lean-toolchain` 让 elan 自动选这个版本，4.37.0 也测过）与 C 编译器（`cc`，gcc/clang 均可，macOS 的 Apple clang 用预设参数即可）。不依赖 Mathlib。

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

## v3.31 变更（Init 逐档 XIII）

- iota 化简：主引数的 whnf 由呼叫端算好传进 `qIotaFall`，不再重算。巢状递回子原本每层多算一倍（指数时间），`String` 的 KMP 证明 `Invariants.inc` 从逾时变成 18 秒，`Nat.lcm_div` 31 → 17 秒。
- `variable` 自动绑定：`variable [BEq α]`、`variable {f : α → β}` 这类写法会先补上 `{α}`、`{β}`。
- `where` 结构实例的栏位接受样式分支（`fst | 0 => 1 | _ + 1 => 2`）。
- 二元关系：一边没有期望型别而失败、另一边能单独 elaborate 时，先做那一边，再用它的型别回头 elaborate 失败的一边。
- `(· < · : α → α → Prop)`：`·` 只在型别标注前面的项里展开，标注套在展开后的 `fun` 上。
- 测试：新增 `tests/kcheck/VarAuto.lean`（11 个常数通过真 Lean 的 kernel）。
- 真 `Init` 逐档：没有错误的档案 226 → 231，逾时 36 → 25，两次都跑完的 630 个档案错误数 9583 → 9409；`Lex` 类档案的错误约减半。
- defeq 快取／lazy delta、`mutual`、`@[match_pattern]`、`<|` 右边的点记法、`rw` 的 unit eta 等移到 v3.32，自举改为 v3.33。

## v3.30 变更（Init 逐档 XII）

- `let rec` 与 `where`：照 Lean 提升成辅助定义 `f.g`。本体用到的外层区域变数与 instance 参数照 `variable` 的纳入规则变成参数（含 do 区块、tactic、match 样式的变数范围），辅助定义之间的相依算两轮，呼叫处换成 `f.g (x := x)`；`where` 支援 `@[attr]`、修饰字、样式分支、同一行开始的子句；`termination_by`／`decreasing_by` 先略过。
- 语法：`⁻¹`（`Inv.inv`）、`xs[i]'h`、`i#n`／`i#'h`（`BitVec`）、`letI`／`haveI`、`let (a, b) := v`、`show T by tac`、`| p₁ | p₂ => e`、do 里匿名的 `have`、结构栏位型别里的具名引数 `(α := α)`。
- iota 化简：主引数的头是定理（如 `Eq.symm h`）时也走 K 化简，字面值 `match` 的 `rfl` 可以过。
- 测试：新增 `tests/kcheck/LetRec.lean`（33 个常数通过真 Lean 的 kernel）。
- 真 `Init` 逐档：没有错误的档案 211 → 226，两次都跑完的 631 个档案错误数 9465 → 9204，`Init/Core.lean` 错误维持 8。`String` 的 KMP 证明在 `]'h` 能剖析后走进没有快取的 defeq 而逾时，列入 v3.31。
- defeq 速度、`mutual` 与互相呼叫的 `where`、没有型别标注的 `let rec`、well-founded 递回、`f.eq_def`、`split`、`dsimp`、`conv` 等移到 v3.31，自举改为 v3.32。

## v3.29 变更（Init 逐档 XI）

- `omega`：照 Lean 的 `Lean.Elab.Tactic.Omega` 移植。整数线性算术（等式消去、`bmod` 处理难等式、Fourier–Motzkin、析取分 case），证明项用 `Init.Omega` 的引理组成，由真 Lean 的 kernel 检查通过；前端处理 Nat／Int／Fin 的比较、`∣`、`¬`、`∧`、`∨`、`↔`、`→`、`∃`，以及 `/`、`%`、`min`、`max`、Nat 转型等。
- `falseOrByContra`：intro、`Decidable.byContradiction`、`False.elim`。
- `xs[i]` 的索引证明在假设找不到时试 `omega`。
- 新工具 `tools/kcheck.lean`：用真 Lean 的 kernel 检查 lean0 写出的 .olean 里每个 theorem／def（含 `sorryAx` 也算失败）；`tools/kcheck_test.sh` 跑 `tests/kcheck/`，CI 加上这一步。
- 真 `Init` 逐档：没有错误的档案 210 → 211，`omega` 的错误 439 → 129，两次都跑完的 633 个档案错误数 9876 → 9646，逾时 26 → 30（omega 通过后后面的步骤跑得更远）。
- `let rec`、`f.eq_def`、`split`、`dsimp`、`fun_induction`、`conv`、`fixedIndicesToParams`、`IndPredBelow` 与 defeq 速度移到 v3.30，自举改为 v3.31。

## v3.28 变更（Init 逐档 X）

- 语法：`↦`、`bif … then … else`、`↑e`、`fun (a, b) =>`、`fun {..} =>`；巢状 `fun |` 的变数不再撞名；tactic 区块里的 `a[i]`、`rw[…]`；`where` 里的注解行；List 的 `<+:`／`<:+`／`<:+:`。
- `congr`／`congr n`：照 Lean 的 `mkCongrSimp?` 产生同余引理（fixed／eq／cast 引数），证明项与真 Lean 相同；子目标依序试 reducible `rfl`、`assumption`、递回分解、预设透明度 `rfl`。
- `ext`／`ext1`：读 `@[ext]` 定理（`extExtension`），依目标型别找候选并照优先序 apply，再用样式 intro。
- 索引证明：`xs[k.val]` 用 `Fin.isLt`；assumption 先找 reducible 相同的假设。`simpa … using e` 只拿 `h` 收尾。
- 使用者 instance 的 DiscrTree 键：隐式的 Sort 引数是 `other`（与真 Lean 相同）。
- 测试：新增 `tests/decl/v328a`、`v328b`，`tests/check/elab` 新增 2 条 #check。
- 真 `Init` 逐档：没有错误的档案 209 → 210，逾时 25 → 26，段错误 3 → 0；两次都跑完的 635 个档案错误数 11117 → 10792；`Init/Core.lean` 错误 15 → 8。
- `omega`、`let rec`、`f.eq_def`、`split`、`dsimp`、`fun_induction`、`conv`、`fixedIndicesToParams`、`IndPredBelow` 与 defeq 速度移到 v3.29，自举改为 v3.30。

## v3.27 变更（Init 逐档 IX）

- 语法：`fun |`／`λ |`、`.` 占位（`(. → .)`）、`sorry`；内建中缀 `≈`、`⊆`、`⊂`、`⊇`、`⊃`。
- tactic：`sorry`／`admit`、`erw`、`haveI`／`letI`（代换，不留 `let_fun`）、`specialize`、`clear`、tactic `if`；`apply` 把项里没指派的 `_` 加成新目标。
- `match h : e with` 与 `rfl` 样式；`cases h` 两边 whnf 后是区域变数时用 `subst`；`subst` 依赖等式本身时用 `Eq.rec`。
- `induction`／`cases … using`：motive 从结论的头推、先当 metavariable（minor 的型别会 beta 化简）、主目标不一定在最后（`Quot.recOnSubsingleton`）、instance 引数合成不了就变成最后的目标；有 index 的 `induction`（motive 抽象 index）；`with` 的名字只给明确栏位。
- 定义相等：`Quot.lift`／`Quot.ind` 化简、`Nat.zero` 与字面量、结构 eta；头是 metavariable 的引数延后比较。
- 具名引数的点记号位置、接收者的型别用 inferType（beta 化简）、型别位置带 `Sort ?u` 再试（`b.casesOn P Q`）、建构子绑定子遮蔽 `variable`、class 的 `outParam` 参数当区域 instance、simp 前处理用 reducible 透明度。
- 排版：`[inst : BEq α]`；`def … where` 用真正的建构子。
- 测试：新增 `tests/decl/v327a`～`v327d`，`tests/check` 新增 9 条 #check。
- 真 `Init` 逐档：没有错误的档案 204 → 209，逾时 27 → 25；两次都跑完的 641 个档案错误数 12071 → 11383；`Init/Core.lean` 错误 78 → 15。
- `omega`、`f.eq_def`、`split`、`ext`、`dsimp`、`congr`、`fixedIndicesToParams`、`IndPredBelow` 等移到 v3.28，自举改为 v3.29。

## v3.26 变更（Init 逐档 VIII）

- `cases`／`induction`／`rcases`／`subst` 会带上依赖主变数的假设（照 Meta 的 revert／intro）。
- `axiom`（olean 写出 `axiomInfo`）；被明确参数遮蔽的 `variable` 不再纳入。
- Eq.rec 等 K 型递回子的化简（`toCtorWhenK`）；`[DecidableEq α]` 这类要展开才看得到类别的区域 instance；class／inductive 标头剩下的 universe 变成 `u_1`；只能消去到 Prop 的 `recOn`。
- 使用者记法：`notation "{" "}"` 不再盖掉大括号、`binop%`／`binrel%`、种类名称撞名时加 `_1`、字串与 `«»` 名称里不做符号替换。
- 新记法：`⊕`、`⊕'`、`×'`、`~~~`、`~`（Perm）、`∅`、集合记法 `{a, b}`；`⟨[…]⟩`、`⟨.x⟩`、`@& T α`；`.rec` 点记号用期待型别的结果型别。
- 函数栏位的 `sizeOf`、`protected` 栏位、olean 写出大于 2^63 的自然数字面量。
- 测试：新增 `tests/decl/v326a`～`v326j`，产生的 olean 与真 Lean 相同。
- 真 `Init` 逐档：没有错误的档案 201 → 204，逾时 33 → 27；两次都跑完的 617 个档案错误数 11203 → 10534；`Init/Core.lean` 错误 247 → 78。
- `omega`、`f.eq_def`、`ext`、`dsimp`、`fixedIndicesToParams`、`IndPredBelow` 等移到 v3.27，自举改为 v3.28。

## v3.25 变更（Init 逐档 VII）

- 定理证明失败但标头正确时照 Lean 以 `sorryAx` 注册，后面用到它的地方不再连锁报错（原本 796 个「rw：不是等式 Sort」都是这种连锁错误）。
- 结构递回与 `match` 定义的逐分支等式定理 `f.eq_i`（照 `Lean.Elab.Eqns`）：`rw [f]` 依序试 `f.eq_1…f.eq_n`，`simp [f]`／`simp only [f]` 换成这些定理；`#check f.eq_2` 这类保留名称用到时才产生。
- `let f (x : A) : B := v`、`intros`、证明无关的 defeq、`scoped`／`local instance` 与 `priority := low`、`[∀ x, Decidable (p x)]` 这类函数型别的 instance 目标。
- `elimMVarDeps`；自订消去子（`customEliminatorExt`），`cases h`（`h : Decidable p`）用 `Decidable.falseTrueCases`。
- `rw` 之后的 rfl 检查对 Nat 字面量算术直接求值（原本会卡住）；whnf 补上 kernel 的 Nat 加速运算 `land`／`lor`／`xor`／`shiftLeft`／`shiftRight`／`gcd`／`log2`。
- 以上产生的证明项与真 Lean 相同。测试：新增 `tests/decl/v325a`、`v325b`、`v325c`、`tests/check/eqns`（21 条 `#check`）。
- 真 `Init` 逐档：没有错误的档案 198 → 201，错误数 15080 → 11361；逾时 22 → 33（不再连锁报错，档案往下跑得更远）。
- `omega`、`f.eq_def`／递回 `unfold`、重叠分支与 well-founded 的等式定理、`split` 的 `match`、`ext`、`dsimp` 移到 v3.26，自举改为 v3.27。

## v3.24 变更（Init 逐档 VI）

- `simp_all`（照 `Lean.Meta.SimpAll`）；simp 进入 `→` 与 `∀`（`implies_congr`／`forall_congr`，contextual 时用 `implies_congr_ctx`）；假设当 simp 规则时照 Lean 的前处理。
- `split`：目标里的 `if`／`dite`，照 `findSplit?`、`byCasesDec`、`simpIfTarget`。
- `rw [f]`／`unfold f` 用 `f.eq_1`；读 `.olean.private`，看得到 `import all` 才看得到的本体。
- 多型范围记法 `a...=b`、`a<...<b`、`*...*`、`a...*` 等（`Init.Data.Range.Polymorphic`）。
- simp 化简结构投影函数（`reduceProjFn?`）、`simp [类别投影]` 在 `.instances` 透明度展开 instance（读 `@[instance_reducible]`）。
- defeq 的结构 eta；`.rec` 一律照 elabAsElim 从期待型别推 motive；`open A B` 依序解析，`open … in` 照 Lean 展开成匿名 section。
- GC 门槛改为存活量的两倍（至少 64 MiB）：lean0 自我编译的回收次数 10 → 7，时间少约 12%。
- 以上产生的证明项与真 Lean 相同。测试：新增 `tests/decl/tac5`、`tac6`、`tac7`、`range`、`simpproj`、`etarec`、`openin`；`init_sample` 门槛 1738 → 1739。
- 真 `Init` 逐档：没有错误的档案 196 → 198，错误数 16797 → 15080；逾时 13 → 22（范围记法与 `String` Pattern 的档案现在能往下跑更多宣告，超过 60 秒门槛）。
- `omega`、递回定义的方程式引理（`rw [f]`／`unfold f` 用在递回定义）、`split` 的 `match` 移到 v3.25，自举改为 v3.26。

## v3.23 变更（tactic 补齐）

- `simpa`（`using e`）、`rw`／`simp` 接受 `↔` 规则；`?_` 与 `refine`、`exists`、`suffices`、`funext`、`rwa`、`change`、`next`、`try`、`first`、`all_goals`、`repeat`、`( … )`、`{ … }`；`trivial` 照 Lean 的顺序。
- `rcases`／`obtain`／`rintro`（`⟨a, b⟩`、`h₁ | h₂`、`rfl`、`_`、`-`）、`by_cases`、tactic `let`、`replace`、`rename_i`、`intro ⟨…⟩`、`left`／`right`、`revert`、`generalize`、`infer_instance`、非递回定义的 `unfold`。
- simp 的前处理照 Lean 产生辅助引理：`@[simp]` 的 `↔`／`¬`／`≠`／`∧`／一般命题定理产生 `X._simp_k`，simp 引数产生 `decl._simp_1_k`。
- 以上产生的证明项与真 Lean 相同；match 的建构子栏位型别照 Lean 做 beta。
- 测试：新增 `tests/decl/tac3`、`tests/decl/tac4`。
- 真 `Init` 逐档：没有错误的档案 195 → 196，错误数下降（`Nat/Lemmas` 300 → 260），逾时 11 → 12。`omega`／`simp_all`／`split`／模组系统移到 v3.24，自举改为 v3.25。

## v3.22 变更（match 与矛盾）

- `nomatch`／`nofun` 的矛盾情形与 `contradiction` tactic（`¬ p` 与 `p`、`a ≠ a`、`¬ (a = a)`、不同建构子的等式、`decide` 为假），空 match、Decidable pattern 都照 Lean 产生。
- match：值 pattern（字串、字元、`UIntN`、负 `Int`）、自动推广依赖判别式的区域变数、巢状 match 依栏位判断分支、第 0 栏的 `|`。
- matcher 与 `_sparseCasesOn` 的编号照 Lean 的 `DeclNameGenerator`（theorem 本体用 `match_p_i`）。
- 自动绑定变数型别里的未知数变成 `{α}`、`Bool` 当型别、instance 的值用分支写、栏位的 `private`、tactic `match`、`<|>`／`>>`、递回子 eta 展开。
- class 型别的 metavariable 指派先做型别检查；instance 键展开 `DecidableRel`；缺少情况的 match 不再在递回型别上无限展开。
- 测试：新增 `tests/decl/match2`。
- 真 `Init` 逐档：没有错误的档案 193 → 195，逾时 9 → 11（`String/Pattern/Char` 的 instance 搜寻变正确但变慢）。`omega`／`simpa`／模组系统移到 v3.23，自举改为 v3.24。

## v3.21 变更（依值型别族）

- 有 index 的型别（`Vec α n`、`Tm : Ty → Type`）：结构递回（`Vec.map` 本体）与 `below`／`brecOn`／`brecOn.eq`，`ctorIdx`、`ctorElim`、`sizeOf`、`noConfusion`、`C.noConfusion`、`inj`／`injEq` 都与真 Lean 相同。
- reflexive 栏位（`(Nat → Tm b)`）的 `sizeOf`／`below`／`brecOn`；3 个以上建构子的 `noConfusionType` 用线性形式。
- 依值 match：同建构子的 injection、判别式精炼到 index 的子项（`P [3]`）、`match h with | rfl`、`Eq.refl _`；`nomatch`／`nofun`（空型别）。
- matcher 重用不比绑定子资讯，也不重用别的 theorem 的 matcher。
- 测试：新增 `tests/decl/vec`、`tests/decl/match_eq`（常数与环境扩充项目都与真 Lean 相同）。
- 真 `Init` 逐档：没有错误的档案维持 193，逾时 8 → 9（`Init/Data/List/Lemmas` 单独跑约 60 秒，v3.20 也一样，平行跑时超过门槛）。`omega`／`simpa`／模组系统与 `nomatch` 的矛盾情形移到 v3.22，自举改为 v3.23。

## v3.20 变更（依值 match）

- 有 index 的型别的 `casesOn` 照 Lean 的 `generalizeIndices` 与 `unifyEqs`（`subst`、`Nat.Internal.elimOffset`、`noConfusion` 推出矛盾）。
- 判别式精炼：分支失败时把判别式型别的 index 加成判别式；最上层的 `_` 先当 metavariable；`rfl` pattern 展成 `@Eq.refl _ _`。
- `Vec.head`／`Vec.tail`／`Vec.map` 的 `match_1`、`match b, h with | _, rfl` 的 matcher 与证明都与真 Lean 相同。
- class 的 instance-implicit 栏位没给值时合成 instance，`e.f` 在 `f` 只有 `[self : C]` 时把 `e` 当 `self`，`‹t›`。
- 测试：新增 `tests/decl/dmatch`、`tests/check/dmatch`。
- 真 `Init` 逐档：没有错误的档案 190 → 193，逾时 7 → 8（`Init/Data/Array/Lemmas` 原本就接近 60 秒的门槛，失败的 match 多了精炼重试）。有 index 的型别的结构递回、injection、`nomatch` 等移到 v3.21。

## v3.19 变更（Init 逐档 III）

- 名称：`protected` 宣告不能用短名解析，`export NS (a b)`。
- elaborator：Miller pattern、universe 约束延后检查、参数预设值 `(x : T := v)`（`optParam`）、`show T from e`、`.c` 展开期待型别再找、期待型别传播照 Lean 4.36、`f do …`、`match d with | y => b` 展成 `let`。
- simp：`simp [f (g _ _) (h _ _)]` 这类套用式参数（证明项与真 Lean 相同）、全域 simp 引理只解码一次、步数上限；`Init/Data/Array/Range.lean` 从逾时变成 7 秒。
- CI：IR 后端 `match` 的「_」分支排到最后（真 Lean `import` 与 ruolean 上 `match_order` 的结果修正），`match_order` 改名 `io_match_order`；`io_gc_long` 的记忆体门槛。
- 测试：新增 `tests/decl/optp`、`elab11`、`simparg`。
- 真 `Init` 逐档：没有错误的档案 188 → 190，逾时维持 7。依值 match 移到 v3.20，`omega`／`simpa`／模组系统移到 v3.21，自举改为 v3.22。

## v3.18 变更（Init 逐档 II）

- instance：`abbrev class`、父 instance 合成、`[x : C]` binder、`Prop` 的 instance 写成 theorem；instance 参数在各辅助常数里的 binder 种类与真 Lean 相同。
- 证明栏位：`noConfusion`／`inj`／`injEq` 略过证明栏位，证明投影是 theorem。
- `subst`、`@&` 借用标记、`protected`、`∀ x ∈ s`／`∃ x < n`、`∉`、`p.1`／`p.2`、`f a ..`、`_root_` 宣告、namespace 内的 `deriving instance`。
- defeq：matcher／`casesOn`／`_sparseCasesOn` 先 iota 再比对、Nat 运算直接计算、`?m := t` 指派原式。
- 测试：新增 `tests/decl/inst2`、`inst3`、`pf1`、`elab10`、`dv2`、`ns3`、`defeq2`。
- 真 `Init` 逐档：没有错误的档案 181 → 188，逾时 13 → 7，当机 4 → 1。80% 的目标顺延到 v3.19（Init 逐档 III），自举改为 v3.20。

## v3.17 变更（structure 与 class）

- `structure … extends`（父结构的子物件栏位、`toParent` 投影、预设值与 `_inherited_default`），产生的常数与真 Lean 相同。
- 具名引数、明确 universe `f.{u}`、宣告的 universe 参数、`<|`／`|>`／`|>.`、implicit lambda。
- `outParam`／`semiOutParam`：期待类型去掉注记、class 投影照 `inferImplicit`、`classExtension` 的 `outLevelParams`。
- `syntax (name := …)`、同一行的 `instance … where`、auto-bound 隐式引数的类型是 `_`。
- 测试：新增 `tests/decl/outp.lean`、`tests/decl/syn.lean`，`tests/decl/macro.lean` 加上 `syntax (name := …)`。
- 真 `Init/Coe.lean` 的 155 个常数与真 Lean 相同；真 `Init` 逐档没有错误的档案 173 → 181。模组系统与其余错误类别移到 v3.18，自举顺延为 v3.19。

## v3.16 变更（依值 inductive）

- `inductive`／`structure`／`class` 改走依值 elaborator：参数与 index 可以是任意类型，universe 多型、`Prop`，结果 universe 自动推断。
- recursor 与辅助常数（`casesOn`、`recOn`、`noConfusionType`、`noConfusion`、`ctorIdx`、`injEq`／`inj`、`sizeOf`、
  `below`、`brecOn.go`、`brecOn`、投影、`_flat_ctor`）照 Lean 产生，层级照 `mkLevelMax'`／`mkLevelIMax'` 化简。
- 文件头照 `module`／`prelude`／`import` 只载入 import 闭包。
- 修好 C 后端 `match` 的列顺序错误（`[(v, w)]` 写在 `(v, (t, l)) :: r` 之前时会配错）。
- 测试：新增 `tests/decl/dind.lean`（101 个常数、185 笔扩充项目与真 Lean 相同）、`tests/io_match_order.lean`。
- 真 `Init` 逐档：没有错误的档案 157 → 173，「无法产生 inductive」90 → 0。`extends`、有 index 的类型的辅助常数移到 v3.17。

## v3.15 变更（Tactic II）

- `decide`：合成 `Decidable p` 实例，kernel 化简到 `isTrue`，产生 `of_decide_eq_true`。
- `simp`：照 `Lean.Meta.Simp` 的主循环（pre 重写、`reduceIte`／`reduceDIte`、`reduceStep`、congruence、post 重写、Nat simproc），
  全域 simp set 从 import 的 olean 读出 `simpExtension` 的 DiscrTree；交换律类引理照 `acLt`（LPO）只往较小的方向重写。
- `simp only`、`simp [h, f, ← e]`、`simp at h`／`at *`（`Eq.mp`＋`assertHypotheses`，结果是 `False` 时关闭目标）。
- `@[simp]` 属性写进 olean 的 `simpExtension`；`:= rfl` 的定理标记 `defeqAttr`；`simp [f]` 产生 `f.eq_1` 并展开定义。
- `omega` 移到 v4.2。
- 测试：新增 `tests/decl/simp.lean`、`simp2.lean`，证明项与 olean 扩充项目和真 Lean 相同。

## v3.14 变更（Tactic I）

- `by` 区块：`rfl`、`exact`、`intro`／`intros`、`apply`、`constructor`、`·`、`rw`／`rewrite`（`←`、多条规则、`at h`）、
  `induction x with | c xs => …`、`cases x with …`、`have`、`show`、`exfalso`、`trivial`、`assumption`、`t1 <;> t2`。
- 证明项照 Lean 的形状产生，与真 Lean 相同：`rw` 用 `kabstract`＋`congrArg`＋`Eq.mpr`（假设用 `Eq.mp`），之后试 reducible `rfl`；
  `induction` 用 `Nat.recAux`／`T.rec`，`cases` 用 `Nat.casesAuxOn`／`T.casesOn` 加等式一般化与 `Eq.ndrec` 代换。
- 目标是 metavariable；`intro`、`have`、`rw … at h` 用延后指派（delayed assignment），最后由内到外解开。
- defeq 补强：lazy delta 照定义高度展开、投影的结构比较、Nat 位移（`a + k =?= b + k`）、卡住的递归子先化简主引数。
- 词首的 `have`／`let` 照 Lean 的 `checkColGt`：值不会吃到下一行同栏的本体。
- 测试：新增 `tests/decl/tactic.lean`（43 个定理，含 `Nat.add_comm`／`add_assoc`／`List.length_append` 量级的归纳证明）。

## v3.13 变更（巨集与语法扩充）

- `infixl`／`infixr`／`infix`／`prefix`／`postfix`／`notation`（含优先序、namespace 里宣告）：展开成一般的套用，产生的
  `ParserDescr`／`TrailingParserDescr` 常数与真 Lean 相同；右手边是常数套用参数的记法登记 unexpander，`#check` 照 Lean 印出记法。
- `syntax` ＋ `macro_rules`、`macro`（右手边是 `` `(…) `` 样板，`$x` 换成引数）。
- 做法：每个命令在词法分析前把使用者符号换成占位记号（`⁅uL…⁆`／`⁅uT…⁆`／`⁅us…⁆`，带优先序与形状），Pratt parser 依形状剖析。
- 还没做：quotation 编译出的 `_aux_…_macroRules_…`／`_unexpand_…` 常数（`olean_cmp` 另外计数）、`$[…]*` 等 antiquotation、
  `term` 以外的语法类别；移到 v4.1。
- 测试：新增 `tests/decl/notation.lean`、`macro.lean`。

## v3.12 变更（Elab V：递归、`do`、`deriving`）

- 结构递归：`def` 里对参数的递归调用照 Lean 的 `Structural` 编成 `brecOn`，产生 `f._f`、`f._unsafe_rec`、`f._sunfold` 与
  `recExt`／`eqnInfoExt`，常数与真 Lean 相同（含巢状 `match`、多个参数、`List`／`Nat`／自订型别）。
- `do` 记法照 Lean 新的 do elaborator：`←`、`let mut`／`x := e`、`if`／`unless`、`for x in xs`（`ForIn`）、`return`、`break`、`continue`、
  `(← e)`，产生的 join point 与 `Bind.bind` 与真 Lean 相同。
- `match` 只列部分建构子时照 Lean 用 `X._sparseCasesOn_N`（`Nat.hasNotBit` 的 catch-all），同档重用。
- `deriving BEq, Hashable, Repr, Inhabited`（`inductive`／`structure` 的 `deriving` 子句与 `deriving instance C for T`），照 Lean 的
  handler 产生命令再 elaborate；参数型别（`[BEq α]`）、namespace 里的型别与 `A.B` 名称都与真 Lean 相同。`DecidableEq`／`Ord` 需要
  tactic，留到 v3.14。
- 结构栏位预设值 `x : Nat := 5` 产生 `S.x._default`；结构实例 `{ x := e }`、`{ s with x := e }`（来源不是区域变数时照 Lean 先 `have`）、
  `{ … : T }`、`{ x, y := e }`，缺的栏位用预设值展开。
- 修正：`level` 照 Lean 化简与正规化、`let` → `have`、`@C _ …` pattern 的参数位置、namespace 里的 `inductive` 名称、
  `I._sizeOf_inst` 当 instance 用、`noConfusionType` 的 universe 名称。
- 测试：新增 `tests/decl/rec.lean`、`do.lean`、`sparse.lean`、`deriving.lean`、`struct.lean`。

## v3.11 变更（Elab IV：型别声明）

- `--check=LIB` 现在也处理 `inductive`／`structure`／`class`／`instance`，`--elab-olean=M` 写出的常数与真 Lean 逐项相同，
  环境扩充（reducibility、protected、namespace、instance 与 DiscrTree 键、class、inline、simp 的 `sizeOf_spec`／`injEq`、matcher…）
  也与真 Lean 相同，所以真 Lean `import` 后 `simp`、`cases`、`induction`、`decide` 与型别类别合成的行为一样。
- `instance` 支援 `⟨…⟩`、`{ x := … }`、`where`、`(priority := n)`；没有名称时照 Lean 的 `mkInstanceName` 产生。
  `class` 的投影是 `[self : C α]`，不产生 `sizeOf`／`inj`。
- 修正：`p.1⟩` 之类紧接 Unicode 符号的数字投影无法词法分析；结构栏位型别里的箭头绑定子改为不可存取的名称（`Q.f (self : Q) : Nat → Nat`）。
- 测试：新增 `tests/decl/types.lean`、`tests/decl/inst.lean`；`tools/decl_test.sh` 另用新工具 `tools/olean_ents.lean` 比对环境扩充项目。

## v3.10 变更（Elab III：声明）

- `LEAN0_OPTS=--check=LIB` 现在也处理声明：`def`／`theorem`／`abbrev`／`example`（含 universe 参数与 `Sort u`／`Type _` 等 level 语法）、
  `namespace`／`section`／`end`／`open`／`universe`／`variable`。加上 `--elab-olean=M` 把 elaborate 出来的常数写成 `M.olean`，
  `leanchecker` 接受，而且与真 Lean 编同一个文件的常数逐项相同。
- `match`（多个判别式）与等式风格的 `def f : T | pats => rhs` 编译成与真 Lean 相同的 matcher `f.match_N`：建构子用 `casesOn`，
  自然数值用 `dite`，`n+1` 是 `Nat.succ n`，多型函数、定理（`f.match_N_1`）与相同 matcher 的重用都照 Lean。
- elaborator 补上递归子的 iota 化简（`theorem (n : Nat) : n + 0 = n := rfl` 可以证）与型别推导时的 β 化简。
- 测试：`tests/decl/`（basic、scope、match）与 `tools/decl_test.sh`（`#check` 与真 Lean 逐字相同、olean 过 `leanchecker`、
  `olean_cmp --all` 比对每个常数）。

## v3.9 变更（Elab II：型别类别）

- `#check` 现在做型别类别合成：从 `Init` 读 instance、预设 instance 与 `@[reducible]`，依优先序回溯搜寻（outParam、区域 instance、
  卡住的问题之后再试），最后套用预设 instance。数字字面值是 `OfNat ?α n`（预设 `Nat`），小数与 `1e3` 是 `OfScientific`（预设 `Float`）。
- 运算子照 Lean 的 `binop%`／`binrel%`／`unop%`：`n + i`（`n : Nat`、`i : Int`）印成 `↑n + i`；coercion 用 `CoeT` 合成后展开，
  型别还不知道时延后（`xs.filter (fun x => x > 2)` 印成 `List.filter (fun x => decide (x > 2)) xs`）。
- 新语法：`if`／`if h :`、`let`／`have`／`show … from`、`⟨…⟩`、`#[…]`、`xs[i]`／`xs[i]!`／`xs[i]?`、`s!"…"`、`∃ x : T,`、`1e3`、
  `<$>`、`>>=`、`<<<`、`&&&`… 与字元字面值；引数用完时填入 optParam 的预设值。
- 测试：新增 `tests/check/elab.lean`（186 条，与真 Lean 逐字相同）。

## v3.8 变更（印出）

- `#check` 的印出改用 Lean 的 `Format` 排版（group／nest／fill，宽度 120），并读 `Init` 的 coercion、结构与 `match` 资讯：
  `↑x`、`{ x := a, … }`、`⟨…⟩`、`match x with | … => …`。新增记法：位元运算、`&&`／`||`、`¬`／`!`／`-` 前缀、`<$>`、`!=`、`⊆`、
  `>>=`…、`if then else`、`xs[i]`、`∃`、`{ x // p }`、范围 `a...=b`、`#[…]`、`h ▸ m`、`have`／`let`；证明印成 `⋯`；
  等于预设值的 optParam 省略；绑定子命名与 Lean 相同（`a✝`、`[T]`）。
- 测试：`Init` 抽样 1810 条中 1738 条（96%）与真 Lean 逐字相同（门槛）；新增 `tests/check/notation.lean`（96 条逐字相同）。
- 修正：字面值样式群组缺少 `_` 后备列，`(0, true) | _` 会吻合 `(0, false)`。新测试 `tests/io_lit_tuple_pat.lean`。

## v3.7 变更（Elab I：`#check`）

- `LEAN0_OPTS=--check=LIB lean0 X.lean`：读真 Lean 4.36 的 `Init`（`LIB` 是 `lib/lean`），对 `X.lean` 里每一行 `#check …`
  做依值型别的 elaboration 并照 Lean 的预设选项印出，例如 `#check List.map` 印出
  `List.map.{u, v} {α : Type u} {β : Type v} (f : α → β) (l : List α) : List β`，`#check fun (n : Nat) => n.succ` 印出
  `fun n => n.succ : Nat → Nat`。
- 内容：`Init` 的 kernel `Expr`／`Level`、universe 与 level metavariable、δ／β／ζ 化简、一阶 unification、型别推导、
  隐式参数插入、`fun`／`∀`／依值箭头、list 与 tuple 字面值、栏位记号 `e.f`；delaborator 有中缀记法、`@`、栏位记号、
  binder 分组、签名模式与 120 字换行。数字目前只有 `Nat`（其他型别要型别类别，v3.9）。
- 测试：`tools/check_test.sh`（有 `Init.olean` 才跑）：`tests/check/basic.lean` 的 114 条与真 Lean 逐字相同；
  `Init` 抽样 1810 条中 889 条相同，作为不可退步的门槛（v3.8 的目标是 95%）。
- 修正：样式中的 `true`／`false` 以前被当成变数（`| X.a n false => …` 会吻合任何 Bool），现在是建构子；
  `!f x` 与 Lean 一样是 `!(f x)`。新测试 `tests/io_bool_pat.lean`。

## v3.6 变更（读真 Init）

- 新的 `.olean` 读取器：读真 Lean 4.36 的 compacted region（`Name`、`Array`、`String`、建构子栏位），
  算出 `Init` 的 import 闭包，读 kernel 常数与 `.ir` 的 IR 宣告。`LEAN0_OPTS=--olean-info=FILE` 印出摘要，
  `--init-sigs=LIB` 列出 38568 个 IR 签名。
- `LEAN0_OPTS="--olean-ir=M --init=LIB"`：型别与真 `Init` 相同的 79 个 prelude 函数（`List.map`、`List.length`、
  `String.append`、`Array.push`…）改呼叫 `Init` 的 IR，在 ruolean 上执行；`--init-repl=LIB` 列出这些函数，
  `--init-diff=LIB:名称` 印出两边的型别。92 个黄金测试输出不变；这样编的 lean0 在 ruolean 上读真 `Init` 自我编译，
  C 与 IR `.olean` 都与原生逐位元相同。
- 汇出函数带 universe 参数：自动系结的型别变数照真 Lean 取 `u_1`…（`Type u_1` 或 `Sort u_1`），明写 `{α : Type}` 的是 `Type`；
  `tools/olean_cmp.lean` 也比对汇出函数的型别（`io_univ`、`io_polyexp`、`io_export` 与真 Lean 相同）。
- 修正：list 样式在不同分支重用变数名称时代换错误；`!` 的运算元优先序与 Lean 相同。
- 新测试：`tests/io_univ.lean`＋`tests/import/io_univ.use.lean`、`tests/io_match_names.lean`、`tests/io_bang_prec.lean`；
  `tools/ir_test.sh` 加上 `--init` 的黄金测试与自我编译。

## v3.5 变更（IR 完整性）

- 多型函数汇出：型别变数变成隐式参数 `{α : Type}`，IR 别名宣告前面多出 `◾` 参数（与真 Lean 的呼叫惯例相同）；
  函数型别的参数（`f : α → β`）也汇出。真 Lean `import` 后可以 `#eval myMap (fun x => x * 10) [1, 2, 3]`，
  `α := Float`、`UInt64` 也正确。有型别类别参数的不汇出。
- mutual 区块也写出 `below`／`brecOn.go`／`brecOn`（`motive_1`…、`F_1`…），真 Lean 可以对 lean0 的 mutual 型别写结构递回；
  `io_inductive` 的 81 个常数与真 Lean 编出的逐项相同。
- inductive 建构子的栏位名称写进 kernel 常数（没有名称的取 `a`、`a_1`…，与真 Lean 相同）。
- `@[extern "c"]` FFI 的 IR 版：写成 `Decl.extern`。同一份 C 档以 `-DLEAN0_FFI_LEAN_H` 编译即改用 lean.h 的 ABI；
  ruolean 用 `--native` 载入，真 Lean 用新的 `LEAN0_OPTS=--ffi-glue` 产生转接函数后 `--load-dynlib`。
- 新测试：`tests/io_polyexp.lean`＋`tests/import/io_polyexp.use.lean`、`tests/io_utf8.lean`（C、IR、真 Lean 三种后端一致）、
  `tests/ffi/ffi_ir.lean`（ruolean 与真 Lean 都执行）。

## v3.4 变更（kernel 常数 II：使用者型别）

- 使用者的 `inductive`／`structure` 也写成 kernel 常数（`inductInfo`、`ctorInfo`、`recInfo`、`casesOn`、`below`／`brecOn`、
  投影函数、`_flat_ctor`），并写出编译器快取（mono／impure 型别、建构子 layout、`structureExt`）。
  真 Lean `import` 后可以对这些型别 `match`、写结构递回、用 `{ x := … }`／`p.x`／`with`，`#eval` 也能编译。
- 参数或回传是使用者型别的函数，只要 lean0 与真 Lean 的值表示法相同（没有 `Bool`／`Char` 纯量栏位、不是 trivial 结构；
  列举可以）也汇出：lean0 自己汇出的函数从 151 个增加到 691 个，真 Lean 可以直接 `#eval compile "…" "" ""`。
- 新工具 `tools/olean_cmp.lean`：把 lean0 写出的常数与快取和真 Lean 编同一个档案的结果逐项比对；
  `tests/io_inductive.lean` 与 lean0 自己（625 个常数、930 个快取项目）全部相同。纳入 `tools/import_test.sh`。
- 新测试：`tests/io_inductive.lean`、`tests/import/io_inductive.use.lean`（`match`、结构递回、结构实例、汇出函数）。

## v3.3 变更（kernel 常数：真 Lean 可以 import）

- IR `.olean` 现在带 kernel 常数：真 Lean `import X` 之后可以 `#check main`、`#eval main`；
  一阶纯函数（`Nat`、`String`、`Bool`、`Char` 及其 `List`／`Option`／`Array`）也以原名汇出，能直接 `#eval square 12`。
- kernel `Expr` 的 `data` 栏位依 Lean 4.36 的公式计算；常数写成 `opaque`，再写出 LCNF 的 impure 签名
  与 `extraConstNames`，让真 Lean 的 `#eval` 编译与 IR 直译器都找得到宣告。
- 86 个黄金测试在真 Lean `import` 后 `#eval main` 输出全部正确，`leanchecker` 全部通过；
  真 Lean `import Lean0` 后可以直接呼叫 lean0 自己的函数。
- 修正（v3.2 引入）：闭包漏掉捕捉 `p.name` 这类点号名称开头的变数。
- 新测试：`tools/import_test.sh`（纳入 `tools/ci.sh`）、`tests/io_export.lean` 与 `tests/import/io_export.use.lean`、`tests/io_clo_field.lean`。

## v3.2 变更（IR 品质：真正的引用计数）

- IR 后端的 RC 改成仿 Lean `ExplicitRC` 的活跃度分析：变数最后一次使用后才 `dec`，还会用到时才在消耗前 `inc`；
  并做借用参数推断（仿 `inferBorrow`，尾呼叫保持自有）。`Array.set!`、`String.push`、`ByteArray.push` 等在独占时就地更新。
- lean0 在 ruolean 上自我编译（输出 C）：峰值记忆体 3.3 GB → 158 MB，时间 7.5 秒 → 3.8 秒。
- 闭包只捕捉本体真的用到的变数（以前捕捉整个作用域，会让输出缓冲区被共用、每次 `push` 都整份复制）。
- ruolean 上的 lean0 现在也能输出 `.olean`（`-o 档案`）：84 个黄金测试编成 C 与 IR `.olean` 都与原生 lean0 逐字节相同；
  lean0 在 ruolean 上把自己编成 IR `.olean`，与原生产生的逐字节相同（IR 的不动点，26 秒）。
- IR 宣告依 `Name.quickLt` 排序写出（真 Lean 对汇入模组的 IR 用二分搜寻）。把 lean0 的 IR 宣告交给真 Lean 的 IR 直译器执行，
  编出的 `.olean` 与原生相同；直接 `import` 后执行还要等 v3.3 写出常数（Lean 靠常数找宣告所在的模组）。
- 新测试 `tests/io_inplace.lean`（20 万次 `set!`、共用阵列不被改到）；`tools/ir_test.sh` 的 `SELF=1` 加上述比对。

## v3.1 变更（Lean IR 输出，ruolean 执行）

- `LEAN0_OPTS=--olean-ir=<模组名> lean0 X.lean > X.olean`：把程式降成 Lean 4.36 的 IR（`IR.Decl`），写进 `.olean`，
  用 `ruolean run X.olean main` 执行。83 个黄金测试在 ruolean 上输出全部正确。
- lean0 自己编成 IR 之后，在 ruolean 上编译 `lean0.lean`，产生的 C 与原生 lean0 逐位元相同（6.4 秒；原生 0.35 秒）。
- `.olean` 写出器的结构共用改用杂凑表（以前是线性串列，大模组要好几分钟，现在 3 秒）。
- 修正：超过 2^31 的 `Int` 字面量改走 `Int.ofNat`（Lean 的 `Int` 小值只到 32 位元）。
- 新测试 `tools/ir_test.sh`（纳入 `tools/ci.sh`，有 `RUOLEAN` 与 `LEAN_LIB` 才跑）。

## v3.0 变更（.olean 写出器）

- `LEAN0_OPTS=--olean=<模组名> lean0 X.lean > X.olean` 写出 Lean 4.36 格式的 `.olean`（compacted region、header v2）：
  物件图后序写出并做结构共用，`Name` 杂凑（MurmurHash64A＋`mixHash`）与基底位址算法都和 Lean 一致。
- 目前写出空模组的 `ModuleData`：对空的 Lean 档，结果与 `lean -o` 逐位元相同（7 个模组名称测试，`tests/olean/`）；
  真 Lean 可以 `import` lean0 写出的模组，`ruolean inspect` 读得懂。程式里的定义要到 v3.1（IR）／v3.2（常数）才写进去。
- 修正：两个 structure 有同名字段时，`x.f` 会取到另一个 structure 的字段位置（执行时当机）。现在依接收者型别找位置。
- 种子模式 `lean --run lean0.lean -o out X.lean` 不再把 `-o` 的输出档误当成依赖介面读取。
- 新测试 `tools/olean_test.sh`（纳入 `tools/ci.sh`）、`tests/io_same_field.lean`。

## v2.11 变更（RC：真实小程式盘点）

- 用三支照真 Lean 惯用写法写的综合程式（`tests/io_rc_prog1..3`）盘点，补上编不过或悄悄算错的地方，输出与真 Lean 4.36 相同。
- `Option`／`Except` 的 do 里，`for`／`while` 回圈内的 `←`、`return`、`throw` 会正确提前结束（以前失败会被吞掉）；`if c then return v` 后面接其他语句。
- structure 字段默认值（`width : Nat := 80`），`{ width := 100 }` 省略的字段取默认值。
- `for (w, n) in …` 解构；字串字面量样式（`| "a" => …`）；`_x` 样式变数；`(·.startsWith "b")`；`max`／`min`。
- 修正：嵌套 `match` 的分支会被内层吃掉（现在照所在列判断，与真 Lean 相同）；字段访问在接收者型别还不知道时报错（改为延后解析）。
- 错误：do 区块里无法解析的语句、重复定义的顶层名称都会报错（以前悄悄丢掉或后者覆盖前者）。

## v2.10 变更（常用语法与 prelude 补齐）

- `let rec`（可用外层参数）、`abbrev`、使用者程式的 `def main (args : List String) : IO UInt32`。
- `for`／`while` 回圈的 `break`、`continue`；`(f x) y` 括号套用；`Id.run do` 在回传 `Option` 的函式里也是纯 do。
- prelude：`mergeSort`／`qsort`（可省略比较函式）、`max?`／`min?`、`trimAscii`、`dropEnd`／`takeEnd`、`splitToList`、
  List 的 `xs[i]!`、`IO.getEnv`、`IO.monoMsNow` 等；`xs.map toString`。
- 修正：`namespace`／`open`／`end` 之后的语法错误不会报错、后面的宣告全部消失。
- 除错：`LEAN0_OPTS=--tokens` 印出前处理后的记号。

## v2.9 变更（真实程式语料）

- 8 支照真 Lean 惯用写法写的小程式（`tests/io_corpus1..8`）全部能编译、输出与真 Lean 相同。
- `Except`、`throw`、型别导向的 `pure`；回传型别是 `Option`／`Except` 的 do 里 `←` 会提前回传。
- `deriving BEq`；`instance : C T := ⟨f, g⟩`；型别类别方法 `Shape.area x`；使用者的 `Add`／`Append` 实例接上 `+`／`++`。
- do 区块的 `match`、`if let`、元组重新赋值 `(a, b) := (b, a + b)`；项层级 `let` 可跨行；`{ x := 1 : T }`。
- 修正：`&&`／`||` 会误吃其他运算子的型别约束；方程式定义 `| 0 => … | n + 1 => …` 回传非 Nat 时报错。

## v2.8.1 修正（macOS／Apple clang）

- 产生的 C 括号巢状太深（prelude 的长字串串接超过 500 层），Apple clang 预设上限 256 层而编不过。
  现在 `++`／`||`／`&&` 的长链重建成平衡树，纯条件的 `else if` 链摊平成 C 的 `else if`，
  过深的纯运算式拆成暂存变数；自编译输出最深 18 层。新增 `tools/cdepth.py`，bootstrap 会检查种子与每个测试的 C 不超过 200 层。
- 种子编译（`lean --run lean0.lean lean0.lean`）印出的 `PANIC at String.fromUTF8!`：词法分析往前看 3 个位元组时会切到中文字中间，
  Lean 端 `strSub` 改用 `String.fromUTF8?`，切不开时回传 `""`（行为与原本 PANIC 后的预设值相同）。bootstrap 现在把种子的 PANIC 视为失败。
- 新增 `lean-toolchain`（4.36.0）；GitHub CI 加 macOS（Apple clang）与 Lean 4.37.0 两个工作。
- 新测试 `tests/io_deep_nesting.lean`（400 段字串串接、400 个元素的串列、400 层 else if、400 个 `||`）。

## v2.8 变更（编译器效能、`^` 运算子）

- 自编译 lean0 从约 0.88 秒降到约 0.20 秒（同一台机器，输出的 C 逐位元相同）：
  全域宣告加上雜湊索引（建构子、函式参数数、栏位、型别、类别、实例查找不再线性扫描）、
  名称解析改雜湊集合、`layoutPos`/`hsKey` 改为 C 内建、Nat 快速路径 inline、
  长字串串接改为字串绳（rope，第一次读取内容时才攤平）。
- `a ^ b`：Nat（平方求幂）、`Int.pow`（指数为 Nat）、`Float`；右结合。
- 修正：两个小 Nat 相乘溢出 62 位元时结果为 0（如 `2^40 * 2^40`），改用溢出检查走大整数。
- bench 门槛收紧：编译 lean0 ≤ 0.60 秒。

## v2.7 变更（ByteArray、二进位 IO、`@[extern]` FFI、管线）

- `ByteArray`：`empty`/`push`/`size`/`get!`/`b[i]!`/`set!`/`++`/`extract`/`toList`/`data`/`foldl`/`==`/`toString`，`String.toUTF8`、`String.fromUTF8!`；push 在独占尾端时就地追加（摊销 O(1)）。
- 二进位档案：`IO.FS.writeBinFile`、`IO.FS.readBinFile`、`IO.FS.writeFile`（为日后输出 `.olean` 打底）。
- `@[extern "c_name"] opaque f : A → B` 与 `@[extern "c_name"] def …`：呼叫使用者的 C 函式（lean0 ABI：参数与回传皆为 `lean0_obj`），辅助函式见 `runtime/lean0_ffi.h`；`lakefile.toml` 新增 `csrc = ["c/ffi.c"]`（lake0 v0.3），范例 `examples/ffi`。
- 管线 `x |> f`、`f <| x`、`xs |>.map f`。
- `IO.println`/`IO.print` 接受任何可 `toString` 的值（`IO.println xs.length`、`IO.println (3, "x")`）。
- `ByteArray.empty.isEmpty` 这类「全域值.栏位」大写链；分档编译时可把别的模组的函式当值传递（`xs.map Lib.f`）。

## v2.6 变更（真 Lean 惯用写法：泛型资料与方程式定义）

- 带参数的 `inductive` 建构子可写箭头签名：`| node : Tree α → α → Tree α → Tree α`；前置点建构子 `.leaf`、`.node l v r`（运算式与样式，依预期型别解析）。
- 方程式风格定义：`def f : Nat → Nat | 0 => 1 | n+1 => ...`（可多个参数 `| a, b =>`）；`n+k` 样式。
- 希腊字母型别变数 `α β`、隐式参数 `{α : Type}`（略过，由自动系结处理）。
- 带型别参数的 `structure Pair (α β : Type)`；`Prod`：`(a, b)`、`α × β`、`p.1`/`p.2`、样式 `(a, b)`、`let (a, b) := e`；`toString`/`==` 与真 Lean 一致。
- 每个 structure 自动产生投影函式 `S.f`（`xs.map Prod.fst`）。
- `(· + 1)`、`(· * ·)`、`(·.length)` 简写；`fun (x : T) => …` 的标注参与型别推断；样式 lambda `fun (a, b) => …`。
- Nat 与 Int 混合运算自动把 Nat 转成 Int（`i + n`、`n < i`）。

## v2.5 变更（Int、Char、匿名建构子、点记法链）

- `Int`：负数、`-x`、任意精度（小整数与 Nat 同表示，溢位自动转大整数）、`/` 与 `%` 为 Euclid 除法（与 Lean 相同）、`Int.toNat/natAbs/tdiv/tmod/sign/toFloat`；`(n : Int)`、`let i : Int := n` 把 Nat 转成 Int。
- `Char` 成为独立型别：`toString 'a'` 印 `a`、字元模式 `| 'a' =>`、`Char.isDigit/isAlpha/toUpper…`；`String.toList/map/foldl` 改用 `Char`。
- 匿名建构子 `⟨a, b⟩`（运算式、样式 `| ⟨a, b⟩ =>`、`let ⟨a, b⟩ := e`）。
- 点记法链 `b.p.x`、`"abc".length`、`'a'.toNat`、全域常数 `origin.x`；全域函式可以当值传递与部分套用（`xs.map (add 10)`）。
- `let x : T := e` 的型别标注现在会检查；`s!"{"xy".length}"` 插值里可以放字串字面值。
- 修正：巢状建构子样式（如 `| ⟨a, _⟩ :: _`）的欄位变数会互相覆写。

## v2.4 变更（数值型别与型别导向派送）

- `UInt8/16/32/64`（取模运算）、`Float`（`1.5`、`2.5e-3`、`-x`、`Float.sqrt/floor/ceil/round/exp/log/sin/cos/pow`、`toString` 格式与真 Lean 一致）。
- 数字字面值的型别由上下文决定（`(3 : UInt8)`、`x + 1`），未定型时为 Nat；型别标注 `(e : T)`。
- 运算子依型别派送：`+ - * / %`、比较、`==`、`++`（List/Array 串接）、位元运算 `&&& ||| ^^^ <<< >>>`；`==` 与 `toString` 支援 List/Array/Option。
- structure 字面值 `{ x := 1, y := 2 }` 与 `{ p with x := 3 }`。
- 单档模式只输出用得到的 prelude 函式；用到 `Float.sqrt` 等数学函式的程式连结时要加 `-lm`。
- 修正 `n % 0`（原本回传 0，现与 Lean 一致回传 `n`）。

## v2.3 变更（Array、点记法、do 记法修正）

- `Array`：持久向量实作（`push`/`set!`/`pop` 不破坏旧值）；`#[1, 2, 3]`、`a[i]!`、`a[i]`、`a[i]?`；
  `for x in arr`；prelude 提供 `map/foldl/foldr/filter/any/all/mapIdx/range/extract` 等（见 `doc/lang.md` §4）。
- 点记法：`x.f args` 依 `x` 的类型派送到 `T.f`（型别未知时延后决定）；`(e).f` 亦可。
- `toString` 依类型派送（Nat／String／Bool／使用者定义的 `T.toString`）。
- do 记法：区块式 `if`／`else if`、循环内提前 `return`、`for _ in`；修正四个原本会静默产生错误程式码的情况
  （区块结尾 `match`、循环内条件赋值、巢状循环外层 `mut`、`for _`）。
- 编译 lean0 自身约 0.45 秒（字串字面值改为每个呼叫点快取一次）。
- 计划：v2.x 余下版本见 `doc/roadmap2.x.md`；产出 `.olean`、衔接 ruolean、走向 Lean 自举与 Mathlib 的长期计划见 `doc/roadmap3.x.md`。

## 文件與範例

- `doc/lang.md`：子集語言參考（詞法、宣告、運算式、prelude、限制）。
- `runtime/prelude.c`：C runtime（含 v2.2 GC）的唯一來源；改動後執行 `tools/genprelude.py` 同步到 `lean0.lean`。
- `examples/gcmulti/`：分檔編譯下跨模組配置的 GC 回歸範例（`tools/ci.sh` 以 `LEAN0_GC=8192` 高壓執行）。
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
- `lake0 build`：读取 `lakefile.toml`（字段 `name`、`src`、`main`、`deps`、`csrc`），
  从主模块沿 `import` 拓扑排序（依赖在前、循环 import 报错、缺模块报错），
  做跨模块顶层重名检查。**分档编译（v2.0）**：每模块先产介面
  `build/<mod>.i0`（`LEAN0_OPTS=--interface`）、再产物件 `build/<mod>.c`
  （`--module` + 依赖 `.i0`）；prelude 只出一次 `build/prelude.c`
  （`--prelude`）；最后 `cc -O2` 一次链接为 `build/<name>`。
- `lake0 build --concat`：保留旧的单档串接路径（剥离 `import` 行后整包编译），
  用于问题二分；`lake0 test --concat` 同。
- `deps = ["../lib"]`：路径依赖；`import` 会先查本专案 `src/`，再依序查依赖的
  `src/`（示例见 `examples/multi` → `examples/lib` 的 `Lib.triple`）。
- `csrc = ["c/ffi.c"]`（v0.3）：`@[extern]` 用的 C 原始档，链接时一起编译并纳入快取键（示例 `examples/ffi`）；依赖套件的 `csrc` 也会一起链接。
- `[[require]]`（v0.3，与 Lake 的 `lakefile.toml` 写法相同）：
  ```toml
  [[require]]
  name = "mathx"
  git = "https://github.com/someone/mathx"
  rev = "v1"            # 分支、标签或 commit，可略（预设远端 HEAD）
  subDir = "pkgs/mathx" # 可略：套件在仓库的子目录

  [[require]]
  name = "lib"
  path = "../lib"
  ```
  git 依赖下载到 `.lake/packages/<name>`，实际 commit 锁在 `lake-manifest.json`（Lake 的 manifest 格式），
  之后的 build 一律用锁定的 commit（删掉 `.lake/` 重抓也一样）；依赖自己的 `[[require]]` 会递回解析；
  `name` 必须与依赖的 `lakefile.toml` 一致。
- `lake0 update [名称]`：忽略锁定，取 `rev` 最新的 commit 并改写 manifest；`lake0 deps`：列出解析后的依赖与 commit。
- 增量快取：分档模式以「该模块源码 + 依赖 `.i0` 累积内容 + 编译器 cksum」
  为每模块键，改一个模块只重编它与其下游；链接键另计。
- `lake0 test`：编译并执行 `tests/*.lean`，有 `tests/expected/<name>.out` 时逐字比对。
- `lake0 run`：build 后执行；`lake0 clean`：清除 `build/`。
- 范例见 `examples/demo`（`../../tools/lake0 run` 与 `../../tools/lake0 test`）。
- 編譯器位置可用 `LEAN0_HOME` 指定（預設以腳本位置推算，需先 `./bootstrap.sh`）。

## 编译速度

- 原生编译器（stage2）编译 fib：约 7 毫秒；编译 lean0 自身：v2.8 约 0.20 秒（v2.7 约 0.88 秒，v2.3 约 0.45 秒（v2.2 约 0.5 秒，v2.1 约 0.9～1.8 秒，视机器而定））。
- 解释执行 lean0（`lean --run lean0.lean ...`）编译 fib：约 2.0 秒，编译 lean0 自身约 17 秒（解释器的开销）。
- `./bootstrap.sh`（默认）：约 44 秒。解释执行只用于必需的检查（种子、与原生一致性），其余全部用原生 stage2。
- 基准测量：`tools/bench.sh [N]`（重复 N 次取最佳，v0.4.0 起提供）。
- 效能门槛（v1.7）：`tools/bench.sh --check` 以预算把关——stage2 编译 fib ≤ 0.10 秒、编译 lean0 ≤ 0.60 秒（v2.8 起；之前 1.50 秒）（可用 `BENCH_MAX_FIB`/`BENCH_MAX_LEAN0` 覆写）；`tools/ci.sh` 会执行。
- `FULL=1 ./bootstrap.sh`：额外用真正的 Lean 做即时比对，并更新黄金檔 `tests/expected/`。

## 記憶體管理（v2.2：保守式 mark-sweep GC）

- C runtime 的唯一來源是 `runtime/prelude.c`；`lean0.lean` 裡的 `def prelude`
  由 `tools/genprelude.py` 生成（`--check` 檢查同步，`bootstrap.sh` 開頭會跑）。
- 堆積：小物件（≤ 4096 位元組）依大小類別放在 64 KiB 對齊區段，大物件個別 `malloc`；
  區段雜湊表把任意位址（含內部指標）對回物件。根為 C 堆疊（`main` 以
  `rt_gcinit(__builtin_frame_address(0))` 記下堆疊底，`setjmp` 溢出暫存器）與
  `rt_root` 登記的靜態槽（零參數常數的 CAF 快取）。`Str`/`Big` 不掃描內容，`Node`/閉包掃描。
- 回收時機：自上次回收後配置量超過 `max(2 × 存活量, 64 MiB)`（v3.24 起是存活量的兩倍，lean0 自我編譯的回收次數 10 → 7、時間少約 12%，堆積峰值約 170 → 285 MB）；空區段回收再利用。
- 字串字面量改為 `rt_lit`：以字面量位址快取一個指向靜態資料的 `Str`，不再每次複製。
- 分檔編譯：每個模組都帶一份 runtime，但所有狀態放在弱符號 `rt_H`，鏈結後共用同一個堆積。
- 環境變數：
  - `LEAN0_MEM=1`：結束時在 stderr 印出
    `[lean0-mem] total=<累計配置> chunks=<峰值區段數> gc=<回收次數> live=<最後存活量> peak=<堆積峰值>`。
  - `LEAN0_GC=0`：關閉回收（等同 v1.5 arena，只配置不回收，供問題二分）。
  - `LEAN0_GC=<位元組數>`：每配置固定位元組數就回收一次（壓力測試用）。
  ```sh
  LEAN0_MEM=1 ./build/stage2 lean0.lean > /dev/null   # 累計約 180 MB，堆積峰值約 50 MB
  ```
- `bootstrap.sh` [3c]：`LEAN0_GC=0` 與 `LEAN0_GC=262144`（高壓）下編譯 lean0 的輸出必須與
  不動點逐位元相同；`tests/io_gc_long.lean`（累計配置約 490 MB）的堆積峰值必須 ≤ 64 MiB。

## 实现要点

- 词法分析：`lexAt` 是一个累加器式的自递归函数，结果反转后得到 `TL`（token 链表）。
- 语法分析：Pratt 风格的优先级爬升；错误时把剩余 token 置为 `TL.nil`，上层据此报告 `#error syntax error`。
- 代码生成：每个值都是 `V`（`intptr_t`）。构造子在堆上分配 `Node { long tag; V f[]; }`。`match` 生成 GNU 语句表达式 `({ ... })` 加 `switch`。`match` 的嵌套深度用来生成不重名的 `_s<d>`、`_r<d>`。
- 运行时（prelude）是一段多行字符串字面量，编译器把它原样输出到每个生成的 C 文件的开头。Lean 侧的内建函数与它的 C 实现语义一致（如 Nat 减法截断、除以零为 0）。
- 堆上对象（`Str`／`Node`／`Big`）由 `rt_allocK` 配置，v2.2 起由保守式 mark-sweep GC 回收（见「記憶體管理」）。`Str` 的字元与表头同一块配置；字面量以 `rt_lit` 指向静态资料。

## 已知限制

- 错误信息较弱：`#error` 附带位置与原因（如「类型不匹配」「没有字段」），
  但不如真 Lean 详细；语法错误统一为 `#error syntax error`。
- 类型为简单单态推断：无依值类型、无宇宙、无证明（完整差异见 `doc/lang.md` §5/§6）。
- Nat 与 Int 混合运算的自动转型只在两边型别当下都已知时发生（如 lambda 参数未标注型别时不会转，须写 `fun (x : Int) => …`）。
- `(fun x => …) a` 这种直接套用括号内 lambda 的写法尚不支援。
- `@[extern]` 的 C 端使用 lean0 自己的 ABI（`runtime/lean0_ffi.h`），与真 Lean 的 `lean.h`（`lean_object*`、引用计数）不相容；Nat 辅助函式只处理小于 2^62 的值。
- GC 为保守式：堆疊与物件中「看起来像指标」的字会让物件多活一轮（不影响正确性）；只支援单执行绪、堆疊向下成长的平台（x86_64/arm64 的 Linux/macOS）。
- 解释执行 lean0 需要解释器有足够的栈；大文件的词法分析依赖尾递归优化。
- 编译管线（v2.1）：纯式内联、非纯式降为语句（`while`/`switch`/`continue`），自尾递回转循环，闭包调用按 arity 走 `rt_ap0..3`；`doc/lang.md` §8。
- 分档编译（v2.0）：跨模块顶层重名仍不允许（`lake0` 建置期拒绝）；
  跨模块 typeclass/字典不支援（链接期未定义符号，loud failure）。
- 版本冻结：v1.9 仅收 bug 修复；v2.0 起走 `doc/roadmap2.x.md`；语法覆盖矩阵见 `doc/lang.md` §6。

## 怎样确认它确实是自举的

`bootstrap.sh` 中的三个 `cmp` 分别检查：解释执行版与 stage1 的输出相同；stage1 编译 lean0 得到的 C 与解释执行版相同；stage2 编译 lean0 得到的 C 与 stage1 相同（不动点）。这说明编译器能够编译自己，并且编译结果是稳定的。
