# Project-42

**A Formally Verified Answer to Life, the Universe, and Everything**

圆周率小数点后第 **999,999,910** 位和第 **999,999,911** 位是否恰好是 **42**？Project-42 用同一个 Python 脚本生成两种 Lean 4 证明工程，分别用显式计算树和递归函数表达这项计算。

给定末位编号 $N\ge 2$，小数点后第一位编号为 1。[`generate.py`](generate.py) 生成的目标定理为

$$
\lfloor 10^N\pi\rfloor\bmod 100=a.
$$

将 $a$ 写成两位十进制数，就得到第 $N-1$ 和第 $N$ 位。例如 $N=33$ 时余数为 2，对应 `02`。

**验证状态**　两版都已通过小规模 Lean 检查。主实例 $N=999{,}999{,}911$ 已完成两版的全量源码生成和关键整数运算预检，完整定理仍待 Lean 检查。

## 从第一个 42 开始

生成工程只需要 Python 3.10 或更新版本的标准库。验证还需要 Lean 和 Lake。生成器固定使用 Lean 4.35.0 和 [mathlib 提交 `56a0058`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679)。首次构建需要联网获取缺失的依赖，或预先准备相应缓存。

~~~sh
python generate.py 93 --verify
python generate.py 93 --mode compact --verify
~~~

两条命令分别生成 `generated/N93/` 和 `generated/N93-compact/`，并检查第 92、93 位是 `42`。去掉 `--verify` 可只生成源码。查看各自的 `Answer.lean` 可以对照同一个 `Project42.answer` 的两种证明。所有 Lean 源码、Lake 配置和验证脚本都由生成器写出。

### 选择能得到 42 的位号

[`positions.txt.xz`](positions.txt.xz)（13,421,852 字节）按升序保存了圆周率前十亿位小数中全部 **10,003,368** 个匹配位置。每行的数字就是可直接传给 `generate.py` 的 $N$，无需加减 1。前十个位置为 93、203、630、702、822、884、911、995、1110、1230，均已用展开版通过 Lean 检查。

生成器用 Python 标准库直接读取压缩包，无需解压到磁盘。也可以自行筛选位号。下面的例子找出不小于一百万的第一个匹配位置，结果为 `1000319`。

~~~python
import lzma

with lzma.open("positions.txt.xz", "rt", encoding="ascii") as f:
    print(next(n for n in map(int, f) if n >= 1_000_000))
~~~

若需反复查找，可用 `xz -dk positions.txt.xz` 保留压缩包并解出 `positions.txt`（98,921,603 字节）。脚本会优先对同目录的明文清单做二分查找。

生成和验证均无需十亿位原始文件。主实例的候选值 42 已内置。其他位号若没有清单或未命中，生成时会用 Python 整数运算计算候选值。已知答案时可用 `--digits 42` 跳过查找和计算。Lean 会独立检查候选值。

## 同一个定理，两种写法

| 主实例，默认参数 | 展开版 `expanded` | 紧凑版 `compact` |
| --- | ---: | ---: |
| Lean 源码行数 | **1,860,332,353** | **386** |
| 文件数，含配置和验证脚本 | 120,553 | 6 |
| 文件总字节数 | 22,246,928,253 | 27,522 |
| 最大单个文件的字节数 | 198,579 | 11,054 |
| 求和树的计算节点数 | 1,851,127,456 | 1,851,127,456 |

**展开版**在 Lean 源码中写出每个叶子和合并节点，默认每个底层模块覆盖 8,192 项。主实例有 112,985 个底层模块。`Tree.certify` 检查索引、长度及三元组的值。上层模块合并相邻区间，复用已验证的结果。

**紧凑版**用 Lean 函数 `binarySum` 递归求和，每段只写起点、长度和递归深度。`binaryCert` 对深度 $d$ 归纳，利用 $0<n\le 2^d$ 证明每个叶子恰好覆盖一项，整段恰好覆盖指定的 $n$ 项。

两版均由 `Cert q a n v` 证明三元组 $v$ 对应底数 $q$、起点 $a$ 和连续 $n$ 项。两版在相同的段边界取整，用 `decide +kernel` 检查整数命题。紧凑版减少了源码量和导入的模块数，仍需计算全部级数项。最终求值集中在 `Answer.lean` 中，单个模块可能需要大量内存。

## 生成与验证主实例

以下命令均不保存完整工程。

~~~sh
python generate.py 999999911 --plan
python generate.py 999999911 --preflight
python generate.py 999999911 --stream-test
python generate.py 999999911 --mode compact --stream-test
~~~

- `--plan` 列出项数、分段数、整数位宽上界和内核数值上限。
- `--preflight` 用 Lean 检查实际指数的幂界，再以合成整数测试接近最大段位宽的乘加和除法。请预留数 GiB 内存。
- `--stream-test` 逐文件生成并统计行数、字节数和 SHA-256。摘要可与[复现记录](#复现记录)核对。

保存工程时任选一种模式。展开版仅源码与配置就需要约 **20.72 GiB**，编译产物和依赖另计。

~~~sh
python generate.py 999999911
python generate.py 999999911 --mode compact
~~~

生成目录可以单独复制到验证机器。准备好资源后，运行对应的 `verify.py`。例如紧凑版使用 `python generated/N999999911-compact/verify.py`。该脚本为主实例设置 `LEAN_NAT_MAX_SIZE=17179869184`，以满足内核对求幂的保守估算。直接运行 `lake build` 不会自动设置此值。加 `--fresh` 可在构建成功后追加一次内核重放。

最终验收需要完整构建成功，核对定理类型和 `#print axioms` 输出。允许的公理仅有 `propext`、`Classical.choice` 和 `Quot.sound`。项目不使用 `sorry`、自定义公理或 `native_decide`。

~~~lean
example : ⌊Real.pi * (10 : ℝ) ^ (999999911 : ℕ)⌋ % 100 = 42 :=
  Project42.answer

#print axioms Project42.answer
~~~

## 证明方法

### Machin 公式与截断误差

令 $A_q=\arctan(1/q)$。由 mathlib 的 [Machin 公式](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Trigonometric/Arctan.html#Real.four_mul_arctan_inv_5_sub_arctan_inv_239) 和[反正切幂级数](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Complex/Arctan.html#Real.hasSum_arctan) 得

$$
\pi=16A_5-4A_{239},
$$

$$
S_q(m)=\sum_{k=0}^{m-1}\frac{(-1)^k}{(2k+1)q^{2k+1}}.
$$

取偶数 $m$，由交错级数的余项界可得 $S_q(m)\le A_q\le S_q(m+1)$。设保护位数为 $g$，令 $G=10^g$ 和 $M=10^N G$。每支选取偶数项数 $m_q$，由 Lean 检查 $q^{2m_q+1}\ge M$，使缩放后的截断误差至多为 1。主实例默认 $g=12$。

| $q$ | 项数 $m_q$ | 首个省略项的指数 $2m_q+1$ | 段数 |
| ---: | ---: | ---: | ---: |
| 5 | 715,338,224 | 1,430,676,449 | 43 |
| 239 | 210,225,532 | 420,451,065 | 13 |

### 段内求和与段间取整

每段至多 $2^{24}$ 项，段长为正偶数。段内按二叉树合并。区间 $[a,b)$ 的整数三元组 $(T,P,H)$ 满足 $H>0$ 且

$$
\frac{T}{H}=\sum_{j=0}^{b-a-1}\frac{(-1)^j}{(2(a+j)+1)q^{2j+1}},
$$

$$
\frac{P}{H}=(-q^{-2})^{b-a}.
$$

第 $k$ 项的叶子取 $(q,-(2k+1),(2k+1)q^2)$。合并相邻的左右子树时，父节点为

$$
(T_LH_R+P_LT_R,\quad P_LP_R,\quad H_LH_R).
$$

从尾段向首段递推，初值 $y=0$。每段执行

$$
y_{\mathrm{new}}=\left\lfloor\frac{MT+Py}{H}\right\rfloor.
$$

由于 $0\le P/H\le 1/2$，后续各段小于 2 的误差传到本段后小于 1，再加上本次向下取整引入的小于 1 的误差，总误差仍小于 2。`stepsBound` 和 `sectionWindow` 将此结论与级数余项界合并，得到 $y_q\le MA_q<y_q+E$。多段时 $E=3$，两支均只有一段时取 $E=2$。

### 确定十进制位

令 $L=16y_5-4(y_{239}+E)$。Machin 公式给出 $L\le M\pi<L+20E$。取 $z=\lfloor L/G\rfloor$，由内核检查

$$
L+20E\le(z+1)G,\qquad z\bmod100=a.
$$

第一个条件确保 $z\le 10^N\pi<z+1$，第二个条件给出所求的两位数字。若区间跨越取整边界，可增大 `--guard` 并在新目录中生成。

### 大整数限制

主实例仅存储 $M$ 就需要约 396 MiB。若一次合并 $q=5$ 分支的所有项，乘积 $MT$ 估计需要 3.19 GiB。分段后，单项分母因子至多占 45 比特，故每段的 $H$ 至多占 $45\times 2^{24}$ 比特。结合 $0\le T,P\le H$ 和 $0\le y\le M$，再用 $10^3<2^{10}$ 可得

$$
MT+Py\le 2MH<2^{4{,}088{,}307{,}801}.
$$

单个乘加结果的数值部分至多约 487.36 MiB。其他操作数、求值缓存和导入模块还需要额外内存。[Lean 4.35.0 的默认数值上限](https://github.com/leanprover/lean4/blob/v4.35.0/src/kernel/type_checker.cpp#L27-L33)为 128 MiB。[求幂预检查](https://github.com/leanprover/lean4/blob/v4.35.0/src/kernel/type_checker.cpp#L587-L601)使用更保守的估算。`verify.py` 为此将主实例的上限调至 16 GiB，这项设置不会预分配内存。

## 参数与恢复

| 选项 | 用途 |
| --- | --- |
| `--digits 42` | 显式给出候选值，须写成两位，如 `02` |
| `--reference PATH` | 从以 ASCII `3.` 开头、数字间无分隔符的文件读取候选值，与 `--digits` 互斥 |
| `--guard 16` | 调整保护位，默认为 12 |
| `--block-size 4096` | 调整展开版每个底层模块的项数，默认 8,192 |
| `-o DIR` | 指定输出目录。已有文件若内容不同，生成器会停止并保留原文件 |
| `--jobs 2` | 验证时设置 `LEAN_NUM_THREADS=2`，Lake 仍可能同时运行多个进程 |
| `--monitor` | 定期报告耗时、进程树采样峰值 RSS 和工程目录文件大小 |
| `--max-memory-gib` | 限制采样的 RSS 之和，共享页可能被重复统计 |
| `--max-disk-gib` | 限制工程目录内普通文件的总大小，包含本地 `.lake`，排除链接、`.project42` 状态目录和外部缓存 |
| `--resume` | 复核并补齐中断的生成任务，或使用 Lake 的增量检查恢复构建 |

监控内存和限制构建资源需要可选依赖 `psutil`。只在生成时限制磁盘可直接使用标准库。以下预算用于演示小实例。

~~~sh
python -m pip install psutil
python generate.py 1230 --monitor --max-disk-gib 1 -o generated/Trial
python generated/Trial/verify.py --monitor --jobs 2 --max-memory-gib 8 --max-disk-gib 32
~~~

构建期间约每 0.25 秒采样内存，每 5 秒扫描目录。预算为软限制，采样间隔和扫描耗时可能导致短时超额。`generate.py --verify` 会把监控和线程选项传给验证脚本。

进度保存在输出目录下的 `.project42/generate.json` 和 `.project42/build.json`。中断后在相应命令中添加 `--resume`，保持位号、模式、候选值、保护位、分块参数和输出目录不变，可以提高预算。已完成的模块可复用，中断的模块需要重算，之前请求的 `--fresh` 会继续执行。

## 复现记录

以下为 Windows x86-64、Lean 4.35.0 和固定 mathlib 本地缓存的一次实测，包含生成、Lean 启动和逐模块检查时间。两种写法都只依赖上述三个标准公理。

| $N$ | 结果 | 展开版行数 | 紧凑版行数 | 展开版耗时 | 紧凑版耗时 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 93 | `42` | 500 | 221 | 23.00 秒 | 19.90 秒 |
| 10,000 | `78` | 18,932 | 221 | 25.16 秒 | 19.44 秒 |

另将段长临时降至 2 项，用 $N=107$ 验证与主实例相同的 43 段和 13 段递推，得到 `08`。主实例的整数预检已通过，完整构建的峰值内存、磁盘和耗时仍未测得。

`--stream-test` 按顺序将每个文件的 UTF-8 相对路径、一个零字节、8 字节大端长度和文件内容送入 SHA-256。下列摘要依次对应主实例的展开版和紧凑版，供核对生成结果。统计不含状态文件、依赖和编译产物。

~~~text
d1c01c74894056fc5cafc8555e954f388cdd094bd30d3f42d56f94bc832dd162
1471f067cf79d4921755d8a6491361f3f2d2939352eb0f1274ad6527e098aadb
~~~

## 测试与发布检查

在仓库根目录运行 [Python 测试](tests/test_generate.py) 和[发布检查](tests/check_release.py)。发布检查会流式解压 `positions.txt.xz`，核对原始文本的 SHA-256，排除明文副本、十亿位原始文件和生成目录，并要求每个文件严格小于 100,000,000 字节。加 `--zip` 可按需创建 `generated/Project-42.zip`。

~~~sh
python -m unittest discover -s tests -v
python tests/check_release.py
~~~

运行 `python generate.py 93 --verify` 后，进入生成的工程，借用固定版本的 mathlib 环境运行 [Lean 测试](tests/lean_checks.py)。

~~~sh
cd generated/N93
lake env python ../../tests/lean_checks.py
lake env python ../../tests/lean_checks.py --compare 10000
~~~

第一条测试先检查正确实例，再要求 Lean 拒绝 16 份错误证书，覆盖错误答案、位号偏移、截断过早、取整跨界、区间重叠或缺失、三元组错误及递归深度不足。第二条在同一位号下比较两版的源码行数和验证耗时。

## 许可证

本项目采用 [MIT 许可证](LICENSE)。
