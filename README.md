# 中央标签双点重心 · Central Goldbach labels and two-point barycenters

**L-goldbach-gn11-central-barycenter** · [原题 / Research desk](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-gn11-central-barycenter) · [English](#english) · [复现 / Reproduction](#reproduction) · [定理索引 / Theorem index](INDEX.md)

**原全称猜想未解决。** 本项目提供本地 Lean 核验的部分定理。没有研究台整题验收或首创声明。涉及三个不同层次的结果，分别改变第四项的素性、父标签的覆盖范围或目标误差。

## 冻结命题

记 $R(n)=\{p<n:p,n-p\text{ 均为素数}\}$。称 $n\le4p\le3n$ 的标签为中央标签。对每个偶数 $n\ge262144$、每个 $e\in\{0,1\}$ 和每个中央 $p\in R(n)$，令 $m=2n+2e$。求不同的 $q,r\in R(m)$，满足

$$m\le4q\le3m,\qquad |q+r-(4p+2e)|\le6.$$

见 [Claim](source/TwoPrimes.lean#L10-L21)。其中只要求 $q$ 居中。已证明 [如果 Claim 成立，强哥德巴赫就成立](source/ClaimDescent.lean)。初始区间在 Lean 内核核验，再把较大偶数写成 $2n+2e$ 递推。这个条件定理保留了对 Claim 的假设。

## 哪些保证可以同时使用

$t$ 为趋于无穷的自然数，$L=\log t$。设 $G_t$ 为 $8t\le n<10t$ 的偶数行及其所有中央标签 $p\in R(n)$ 组成的有序对集。以下对数幂指数是事先固定的自然数。没有给出从 262144 起便可使用的渐近阈值。

| 保留的要求 | 已核验范围与限制 |
|---|---|
| [误差至多 2，第四项允许 P₂](P2.md) | 存在同一族 $E_t\subseteq G_t$，对任意 $A$ 在充分大时有 $\#E_t L^A\le\min(t^2,\#G_t)$，且 $\#G_t\ge t^2/(256L^2)$。在其余位置，对两个分支和每个合规位移均有严格多于 $t/(2\cdot10^{12}L^4)$ 个不同 $q$。$q,m-q,r$ 为素数，$m-r>1$ 按重数至多含两个素因子，每个素因子 $\ell$ 满足 $\ell^{12}>t$。|
| [误差为零，四项都是真素数](source/BiasGap.lean) | 在 $G_t$ 中固定正比例的父标签上，两个分支同时有 $\gg t/L^4$ 个不同的真素数首项。对每一个这样的父标签和分支，第四项的 Liouville 符号和 $S$ 满足 $S\le(1-\eta)T$，其中 $T$ 是该目标的 P₂ 票数，$\eta>0$ 一致。|
| [固定父素数，首步精确，后续无限传递](source/BiasLaunch.lean) | 令 $h=\lfloor t/4\rfloor+1$，$I$ 为 $(16h,17h]$ 内素数。任给 $\epsilon>0$，除至多 $\epsilon\#I$ 个 $p$ 外，$I$ 中每个 $p$ 都有至少 $\delta\#I$ 个 $s\ne p$ 作搭档。对 $n=p+s$ 和每个分支都有 $\gg t/L^4$ 个首步精确四素数标签可接上 [可编程路径](SHADOW.md)。后续各步是误差至多 2 的 3+P₂。常数可依赖 $\epsilon$。无限多位可自由指定，未保证任意预设整条串。|
| [几乎每行全部中央位置，四真素数](source/PrimeRows.lean) | 对任意 $A,B$，充分大时至多排除 $t/L^A$ 行。其余每行每个中央位置、两个分支、所有合规目标 $y$ 和 $1\le d\le L^B$ 都有 $z\equiv y\bmod 6d$，满足 $\lvert z-y\rvert L^B\le t$。目标 $z$ 处至少 $t/(2\cdot10^9 L^4)$ 个首项。这里给出的移动量上界 $t/L^B$ 仍随 $t$ 增大。|

合规指 $y=4p+2e+2j-6$，$0\le j\le6$，且 $3\mid m$ 或 $m\equiv y\bmod3$。每个分支总有合规目标距离 $4p+2e$ 至多 2。表中各行的见证及例外集不能随意合并。特别地，二维平均的例外允许整行失效，任何固定 $B$ 都不能使 $t/L^B$ 有界。

## 进一步的逐行结果

* [保留真实父标签](DUAL.md)　在 $[2X,4X]$ 内固定正比例的偶数行中，每行固定正比例的中央父标签同时适用于两个分支。每个分支都精确求和，四个素数两两不同。每行至少 $X/(8c_1\log^2 X)$ 个这样的标签，每个分支至少 $c_0 X/(2\log^4 X)$ 个首项，其中 $c_0,c_1$ 是绝对正常数。
* [只保留父项的一个素数](BOOST.md)　在 $[8t,10t)$ 内至多去掉 $t/\log^A t$ 行，每个其余偶数行、每个分支分别给出至少 $t/(C\log t)$ 个可用素数 $p$。四个子素数两两不同且均在中央。只保证 $\gcd(n-p,6)=1$，不保证两个分支使用同一批 $p$。
* [指定素数后再找伙伴](LOCAL-PARTNERS.md)　区间 $(16t,17t]$ 的素数中保留至少 $1-L^{-a}$ 比例。每个保留素数 $p$ 对每个 $1\le d\le L^b$ 都有许多 $s\ne p$，满足 $s\equiv p\bmod d$ 及 $|s-p|<t/L^b$。在 $n=p+s$ 上两个分支首步均精确。后续沿可选路径，每一步可选择误差至多 2 的 3+P₂，或误差至多 $2+S/\log^v S$ 的四真素数，$S$ 为该步尺度。详见[可移动窗口](MOVING-WINDOWS.md)和[路径限制](INTERVAL-LAUNCH.md)。

* [后继行的覆盖率](FOREST.md)　在几乎每个起始行，对每个深度 $k$，至少 $1-1/(2\log^a t)$ 比例的前缀允许再接可选的无限后缀。两种放宽可以按步选取。另有[互不重复的首步](DISJOINT-REPLIES.md)和[全程无重叠的多路径结果](FRESH-ROUTES.md)。选择顺序见各自定义。

* [跨行共用模板](SYNCHRONIZED.md)　先排除少数行，再选任意不超过 $\log^c t$ 个保留半行。即使相隔很远，也能共用一条位串模板。另有[八个精确起点](EIGHT-ROOTS.md)共用一片无重叠森林的结论。首步之后仍需选择放宽方式。

**有限核对。** [逐行计算](FINITE.md)在 $262144\le n\le1048574$ 全部偶数行、两个分支、每个中央整数位置上均找到了四真素数、误差至多 2 的解。57 个选定行另用独立程序核对。整个区间是计算证据。[Lean 端点定理](source/FiniteCases.lean)对 $n=262144$ 核验了原题误差界 6 下两个分支的所有中央整数位置。

**另有条件性结果。** 接受 [Teräväinen 预印本的一个明确特例](TRANSFER.md) 后，两个分支的四真素数和误差至多 2 可以同时覆盖几乎每一行里的几乎每个真实父标签。该输入仍为 Lean 的定理参数。[十个线性式的估计](TEN.md)进一步要求四个子素数两两不同、全部居中。在 $35t\le4n\le36t$ 的几乎每个偶数行，两个分支可取同一偏移，每个分支有至少 $\rho(n)t/(C_{10}\log^2 t)$ 个真实父标签。[比例版本](source/TenRatio.lean)还保证每支至少保留全行真实中央父标签的 $1/(14C_*)$，其中 $C_*$ 是 Singular.cost。这个比例版本允许两支使用不同的标签集合。

**同一标签的加强。** 仍假设上述短区间估计，固定自然数 $A,b$。充分大时，在 $35t\le4n\le36t$ 的偶数行中，至多排除 $t/\log^A t$ 行。在每个保留行令 $H=\{p\in R(n):n/2<p\le6t\}$。有 $|H|\ge t/(16\log^2 t)$。除至多 $|H|/\log^b t$ 个标签外，$H$ 中每个标签都能选一个同时适用于两支的偏移 $d\in\{-2,0,2\}$，使每支的四个子素数全部居中且两两不同。偏移可随标签变化。见[共同标签](source/DenseResult.lean)。另一个[相对比例定理](source/DenseFraction.lean)保证满足两支要求的这一类标签至少占全行真实中央父标签的 $1/448$。若要求整批标签共用一个偏移，[共同偏移定理](source/DenseCommon.lean)保证比例至少 $1/1344$。这些加强都保留同一个外部分析假设。

## English

The universal problem **remains open**. The Lean statements here are partial results with local proof checks. No priority or official acceptance is claimed.

For each even $n\ge262144$, $e\in\{0,1\}$ and prime $p$ with $n-p$ prime and $n\le4p\le3n$, put $m=2n+2e$. The conjecture requires distinct $q,r$ with $q,m-q,r,m-r$ prime, $m\le4q\le3m$ and $|q+r-4p-2e|\le6$. The implication from this conjecture to binary Goldbach uses a kernel-checked base and a conditional induction.

* [3 primes and a P₂](P2.md) gives one exceptional family smaller than every fixed inverse log power in relative size among ordered central prime parents. It treats both branches and all admissible shifts together. The fourth entry can be a semiprime.
* [Exact four-prime overlap](source/JointOverlap.lean) yields simultaneous exact sums for both branches on a fixed positive fraction of parents. [Signed totals](source/BiasTotal.lean) include even the exceptional parents at the central target. The gap follows from certified prime counts. No pointwise cancellation estimate is assumed.
* For each fixed tolerance $\epsilon>0$, the [first-step theorem](source/BiasLaunch.lean) holds outside an $\epsilon$ fraction of primes in $(16h,17h]$, $h=\lfloor t/4\rfloor+1$. At least a fixed positive fraction of partners there give $\gg_\epsilon t/\log^4 t$ distinct exact four-prime choices on each branch. These choices admit [infinite continuations](SHADOW.md) with three primes and a P₂ at each later step. The masks allow simultaneous assignments at steps 1, 2, 4, 8, … of a continuation.
* [Typical rows](source/PrimeRows.lean) allow all central positions on all but $t/\log^A t$ rows in $[8t,10t)$ for fixed $A,B$ and large $t$. For both branches, each admissible $y=4p+2e+2j-6$ and each integer $1\le d\le\log^B t$, some $z\equiv y\bmod 6d$ within $t/\log^B t$ of $y$ supports at least $t/(2\cdot10^9\log^4 t)$ distinct first labels with all four entries prime. Admissibility means $0\le j\le6$ and $3\mid m$ or $y\equiv m\bmod3$. The allowed displacement bound grows without bound.
* The [finite tests](PARITY.md) use exact integer or rational bounds. They do not settle the missing general collision inequality. No claims for every row follow from the estimates for almost all rows.

* [Row density](DUAL.md) gives a fixed positive fraction of the even rows in $[2X,4X]$, each with a fixed positive fraction of genuine parents supporting both branches, exact sums and four pairwise distinct primes. [Boost](BOOST.md) reaches almost all rows if the complementary parent is only required to be coprime to 6.
* [Local partners](LOCAL-PARTNERS.md) allows the choice of a retained prime first, then a small modulus, with many nearby partners giving exact four-prime first steps. [Continuations](INTERVAL-LAUNCH.md) can alternate the fourth-entry and unbounded-error relaxations.
* [Prefix coverage](FOREST.md) gives a density estimate uniform over all depths from almost all starting rows. [Disjoint transitions](FRESH-ROUTES.md) can be assigned to many paths at once subject to capacity and branch restrictions.
* [Shared templates](SYNCHRONIZED.md) apply to arbitrary polylogarithmic sets of separated retained roots. [Eight exact starts](EIGHT-ROOTS.md) can continue in one disjoint forest with the two later relaxations.
* [Exhaustive computation](FINITE.md) on all even rows from 262144 through 1048574 found four-prime solutions with error at most 2 for every central integer and both branches. A second program directly checked 57 selected rows. Only the stated [finite Lean lemmas](source/FiniteCases.lean) have kernel verification.
* **Conditional results.** The [transfer guide](TRANSFER.md) isolates a short-interval estimate from a 2026 preprint. With this input the proof covers almost all genuine parents in almost all rows on both branches, with four true primes and error at most 2. The external theorem remains an explicit Lean premise. With this same premise, a separate [ten-form estimate](TEN.md) gives at least $\rho(n)t/(C_{10}\log^2 t)$ genuine parents per branch on almost every even row in $35t\le4n\le36t$. All four child primes are central and distinct. The [relative bound](source/TenRatio.lean) retains at least a $1/(14C_*)$ fraction of all central prime parents per branch, where $C_*$ is Singular.cost. One common displacement works for both branches, though the two parent sets may differ.

部分模块采用独立入口。特别是 JointOverlap 与 RowSpectrum 都定义了 Barycenter.Diagonal.rich，应在不同 Lean 文件中分别导入。复编脚本按各自的依赖顺序逐文件核验。

Use separate Lean entry files for independent branches. In particular, JointOverlap and RowSpectrum both declare Barycenter.Diagonal.rich. A combined import of those modules fails. The replay checks each module against its own listed dependencies.

* [Simultaneous parents](source/DenseResult.lean) under the same interval estimate retain all but a $\log^{-b} t$ fraction of prime parents with $n/2<p\le6t$ on all but at most $t/\log^A t$ even rows in the strip $35t\le4n\le36t$, for fixed $A,b$ and sufficiently large $t$. Each retained parent admits one displacement in $\{-2,0,2\}$ for both branches, with four distinct central primes per branch. The displacement can depend on the parent. The [relative version](source/DenseFraction.lean) guarantees at least $1/448$ of all central prime parents on each retained row. [Requiring a single displacement](source/DenseCommon.lean) across all selected labels and both branches retains at least $1/1344$.

## Reproduction

Lean **4.36.0** · [Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) · Python 3.10+.

从仓库根目录运行。以下命令先校验分发文件、已有证明日志和有理数证书，再从源码复编。需要 Git、Python、elan 和可用的 Mathlib 依赖。已有 [固定版本的 Lake 工程](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/7c91a6ce63acb0eaca4d9473a2e7e7bb1c83b599/lean) 时也可按 [P2.md](P2.md) 直接复用该环境。

From a fresh checkout, verify the distribution before generating any new data. Run the following from the repository root. The first three commands inspect supplied evidence. The last two actually recompile and audit the new logs.

```sh
python verify.py
python audit.py --logs verified
python recount.py
lake update
lake exe cache get
lake env python replay.py --threads 3
python audit.py
```

The dependency index [order.json](order.json) records hashes and build order. The [recorded logs](verified/) are separate from fresh outputs in `build/` and `recheck/`. Only matched outputs are reused with `--resume`. See [axioms.tsv](axioms.tsv) for the reports. All listed dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`. Many theorems take explicit hypotheses. A short axiom list does not discharge those hypotheses. Use `python find_collision.py` and `python collision_sample.py` for the separate finite tests. Additional deterministic checks are available via `python -B row_sample.py` and `python -B nine_sample.py`. The scripts write their CSV files, so run them in a scratch copy when preserving a verified checkout.

**来源与披露 / Sources and disclosure.** AI systems assisted the mathematical exploration, Lean development, checks and writing. See [attribution and applicable licenses](SOURCES.md), the [theorem index](INDEX.md) and [citation metadata](CITATION.cff). Cite the exact commit and the underlying sources. No global novelty claim has been evaluated.
