# 同一偏差下有多少个不同首标签？ / How many distinct first labels per shift?

**中文** · 双点重心问题的一项部分结果。文件为 `AbundantTwo.lean`，命名空间为 `Barycenter.AbundantTwo`。关键定理 `many_two` 和 `many_near` 没有未证明的数学假设。

### 结论与量词

所有对数均为自然对数，$t,n,p,e,j,q,r$ 为自然数。令

$$
T_t=\{(n,p):8t\le n<10t,\ n\le4p\le3n\},\qquad
G_t=\{(n,p)\in T_t:n\text{ 为偶数},\ p,n-p\text{ 均为素数}\}.
$$

有一族由 `excluded t` 明确定义的例外集 $E_t\subseteq T_t$。对每个固定自然数 $A$，存在 $t_0(A)$，任意 $t\ge t_0(A)$ 均满足

$$
|E_t| (\log t)^A\le \min\{t^2,|G_t|\}.
$$

对每个 $(n,p)\in T_t\setminus E_t$、每个 $e\in\{0,1\}$ 和 $j\in\{0,\ldots,6\}$，置 $m=2n+2e$、$y=4p+2e+2j-6$。如果 $3\mid m$ 或 $y\equiv m\pmod 3$，下列条件下**不同的 $q$ 的个数**严格大于

$$
\frac{t}{2\cdot 10^{12}(\log t)^4}.
$$

- $q,r<m$，$q\ne r$，$m\le4q\le3m$，$q+r=y$。
- $q,m-q,r$ 均为素数。
- $u=m-r>1$，$\Omega(u)\le2$，且每个素因子 $\ell\mid u$ 均满足 $t<\ell^{12}$。这里 $\Omega$ 按重数计。

固定 $y$ 后 $r$ 由 $q$ 唯一确定。只要求 $q$ 在中央。两分支和所有满足模三条件的偏差共用同一个 $E_t$。进一步，`many_near` 为每个 $e$ 选出一个 $y\equiv m\pmod 3$ 且 $|y-(4p+2e)|\le2$，在这个 $y$ 上也有同一下界。$G_t$ 只用作相对规模的参照，逐项结论覆盖 $T_t\setminus E_t$。

下界系数独立于 $A$。证明没有给出可用的 $t_0(A)$，不能从中读出原题的起始尺度。仍有二维例外集，且 $m-r$ 可以是半素数，包括两个相同素因子的情形。此结论没有证明原题要求的全称四素数断言。

### 方法

1. 在陈氏换筛的逐行计分中，将对角点 $y/2$ 与所有可能给出合格解的首标签合成一个集合。对解太少的行，这个集合的大小至多 $t/(10^{12}\log^4t)$。集合外沿用换筛对坏项的分类，集合内按标签个数支付代价。这样得到的是去重计数。
2. 写 $P(b)=\prod_{\ell\le b,\ \ell\text{ prime}}(1-1/\ell)$。保留素数权中的三个 $P(b)$ 因子，每个被移除标签的权重至多 $(4P(b)\log t)^3$。Mertens 第三定理和选参给出 $P(b)\log b\le1$、$\log b\le1200\log v$、$\log v\le2\log t\,P(z)/P(v)$。这些估计使损失降到第四次对数幂。
3. 在 `economic` 中记 $L=\log t$、$B=\log b$、$D=P(z)/P(v)$，$F$ 是待估集合的大小，$V$ 是误差预算。关键不等式为

$$
F\frac{t}{9600 B^4}\frac D{100}\le
F\cdot2(4P(b)L)^3\frac{t}{10^{12} L^4}+25LV .
$$

乘以 $2304000000 B^3 L$ 后，左侧至少为 $Ft$。右侧第一项的两倍至多为 $0.589824 Ft$，第二项的两倍至多为 $L^{12}V$。因此 $Ft\le L^{12}V$。最后对两个区间、十四组位移作并集估计，再利用 $|G_t|$ 的下界转成相对估计。去掉对角项的 $+1$ 后得到上面的显式常数。

## English

**Scope.** This is a partial result on the two-label barycenter problem. The Lean theorems `Barycenter.AbundantTwo.many_two` and `many_near` have no unproved mathematical hypotheses.

Let $T_t$ consist of all natural pairs $(n,p)$ with $8t\le n<10t$ and $n\le4p\le3n$. Let $G_t$ restrict $T_t$ to even $n$ and prime $p,n-p$. Logs are natural. There is a specified family $E_t\subseteq T_t$ such that, for each fixed $A\in\mathbb N$ and all sufficiently large $t$ depending on $A$,

$$
|E_t|(\log t)^A\le \min\{t^2,|G_t|\}.
$$

For every $(n,p)\in T_t\setminus E_t$ and every $e\in\{0,1\}$, $j\in\{0,\dots,6\}$, put $m=2n+2e$ and $y=4p+2e+2j-6$. Whenever $3\mid m$ or $y\equiv m\pmod3$, there are strictly more than $t/(2\cdot10^{12}(\log t)^4)$ **distinct first labels** $q$ such that for some $r$,

- $q,r<m$, $q\ne r$, $m\le4q\le3m$, and $q+r=y$,
- $q,m-q,r$ are prime,
- $u=m-r>1$, $\Omega(u)\le2$ counting multiplicity, and every prime divisor $\ell$ of $u$ satisfies $t<\ell^{12}$.

The same exceptional set works for both branches and all admissible shifts. For each branch `many_near` also supplies one $y\equiv m\pmod 3$ within distance two of $4p+2e$, with the same lower bound. Only $q$ must be central. The coefficient is absolute. No usable onset $t_0(A)$ is exhibited. The fourth entry may be semiprime, including a prime square, and the exceptional set is two-dimensional. The original universal four-prime problem remains open in this work.

**Proof method.** At each position, remove the diagonal and all distinct qualifying first labels before applying the defect estimate in the switched sieve. On a low-count position, there are at most $t/(10^{12}\log^4t)$ removed labels. Retaining the local density $P(b)$ in each of the three prime weights bounds the cost of a removed label by $(4P(b)\log t)^3$. Mertens' third theorem and the level choices yield $P(b)\log b\le1$ and $\log b\le1200\log v\le2400\log t\,P(z)/P(v)$. In the displayed inequality above, $L=\log t$, $B=\log b$, $D=P(z)/P(v)$, $F$ counts the low-count positions and $V$ is the error allowance. Multiplication by $2304000000 B^3L$ absorbs the removal cost and yields $Ft\le L^{12}V$. Taking the union over two intervals and fourteen shifts preserves any fixed log saving. The lower bound for $|G_t|$ supplies the relative estimate.

## 复核与依赖 / Verification and sources

- **源码 / Source** — `AbundantTwo.lean` imports `FourthTwo`. SHA-256 `5c8adcc4067920c5b8c1bf2c42fee6f9b931f032caf434f122d19833574ba69c`. The file is assembled from the proof sections listed below. No preprocessing is needed to compile it.
- **编译 / Build** — 在固定 Lean 4.36.0 与对应 Mathlib 的 Lake 工程中运行下列命令，令 `BUNDLE` 指向包含 `source`、`order.json` 和 `replay.py` 的复现目录。其清单应含 `AbundantTwo`。Run in the pinned Lean 4.36.0 / Mathlib Lake project. Set `BUNDLE` to the replay directory containing `source`, `order.json` and `replay.py`, with `AbundantTwo` listed in the manifest.

```sh
lake env python "$BUNDLE/replay.py" --threads 2
```

- **单文件重查 / Single-module check** — 完成依赖编译后，可从同一工程以 Python 运行下面的命令重查此文件。After building its imports, this command rechecks the module in the same project. Here `BUNDLE` is an exported environment variable.

```sh
lake env python -c 'import os,pathlib,subprocess; b=pathlib.Path(os.environ["BUNDLE"]).resolve(); os.environ["LEAN_PATH"]=str(b/"build")+os.pathsep+os.environ.get("LEAN_PATH",""); subprocess.run(["lean","-j2","-DwarningAsError=true","-DautoImplicit=false","-DrelaxedAutoImplicit=false","-R",str(b/"source"),str(b/"source"/"AbundantTwo.lean")],check=True)'
```

- **公理 / Axioms** — 原编译日志中有 19 项 `#print axioms`，均仅列出 `propext`、`Classical.choice`、`Quot.sound`，退出码为 0。The initial compile exited successfully. All 19 audited declarations list only those three standard axioms.

| 内容 / Item | 文件与定位 / Source location |
|---|---|
| 核心定义 / Centrality and Goldbach labels | `TwoPrimes.lean`, definitions `Mid` and `Pair` |
| 基准集合 / Reference populations | `ThreePrimes.lean`, `tested`, `actual`, `actual_lower` |
| 换筛 / Switched sieve | `ChenSwitch.lean`, `ChenBoard2.lean`, `ChenSelect.lean` including `Strict2` and `select_sizes` |
| 两项已证输入 / Discharged inputs | `FourthThree.lean`, `Barycenter.Frequencies.Grid.input3` and `ChenSignal.lean`, `Barycenter.Chen.signal`, both imported by `FourthTwo.lean` |
| 第三 Mertens 定理 / Third Mertens theorem | `AnalyticNumberTheory/PrimeDistribution/Chebyshev.lean`, `mertens_third_theorem_tendsto`, adapted from [lixiang90/AnalyticNumberTheory-Lean](https://github.com/lixiang90/AnalyticNumberTheory-Lean) under Apache 2.0. See the import sources and accompanying license. |
| 去重计数前身 / Precedent for counting labels | `RichThree.lean`, earlier three-factor version in the same research project. No import of this file is needed. |
| 密度与选参 / Density and levels | `AbundantTwo.lean`, lines 19–149 |
| 去重、代价、换筛 / Counting, costs and switching | `AbundantTwo.lean`, lines 160–393 |
| 吸收与例外 / Absorption and exceptions | `AbundantTwo.lean`, lines 407–635 |
| 显式下界 / Explicit cardinality bound | `AbundantTwo.lean`, lines 637–715, especially `many_two` and `many_near` |
