# 从 3+P₂ 到四素数的精确判据 / Exact tests for four prime entries

## 用途与限制

目标为哥德巴赫研究台的 L-goldbach-gn11-central-barycenter。这里给出可复用的计数恒等式、若干强制素性的情形、碰撞充分条件与有限检验。**尚待证明一般位置的碰撞上界，原有平均结论中的例外集也尚未消除。** 此材料无整题解答或优先权声明。

设 $m=2n+2e,\ e\in\{0,1\}$，$y=4p+2e+2j-6,\ 0\le j\le6$。容许位移指 $3\mid m$ 或 $y\equiv m\bmod3$。候选集 $Q_t(m,y)$ 即 AbundantTwo.tickets。对 $q\in Q_t$，令 $r=y-q,\ s=m-r$。有 $0<q,r<m,\ q\ne r,\ m\le4q\le3m$，且 $q,m-q,r$ 均为素数。第四项 $s>1$ 至多有两个素因子，按重数计，任一素因子 $\ell$ 都满足 $\ell^{12}>t$。

**量词。** 下列有限恒等式对任意整数 $t,m,y\ge0$ 成立。涉及平均数量的推论则对每个固定自然数 $A$、每个充分大的整数 $t$ 成立。存在公共例外集 $F_t=$ AbundantTwo.excluded t，满足
$$
|F_t|(\log t)^A\le \min(t^2,|\mathrm{actual}(t)|).
$$
其中 actual 是 $8t\le n<10t$ 内所有偶数 $n$ 与中央素数分拆标签 $p$ 的有序对集，即 $p,n-p$ 均为素数且 $n\le4p\le3n$。对这一范围中满足中央不等式、$(n,p)\notin F_t$ 的位置，两个 $e$ 与所有容许 $j$ 同时享有 $T=|Q_t|>t/(2\cdot10^{12}\log^4t)$。只有在另行满足下述碰撞界时才得到相应的四素数数量。这里的阈值没有给出有效起始尺度。

## 1. 精确计数、镜像和余数

写 $\lambda(s)=(-1)^{\Omega(s)}$，$S=\sum_{q\in Q_t}\lambda(s)$，$P$ 为第四项真素数的票数。候选中 $1\le\Omega(s)\le2$，因此 $2P=T-S$。一般实权 $w(q)$ 下有
$$
2\sum_{q\in Q_t,\ s\ {\rm prime}} w(q)=
\sum_{q\in Q_t}w(q)-\sum_{q\in Q_t}w(q)\lambda(s).
$$
权非负时，严格正差等价于存在一张正权真素数票。若令 $t=0$，七个 $j$ 的总差为正与原题对该 $(n,p,e)$ 的存在命题等价。直接假设总差为正不会产生独立的数论依据。

真素数票恰好满足 $m-q\in Q_0(m,2m-y)$。镜像侧改用尺度 $u$ 后，损失票数的 12 次方至多为 $u$。若 $m=y$，则 $s=q$ 且 $S=-T$。若 $2r=m$ 或 $s^6\le t$，同样能强制第四项为素数。这些结论只约束已有候选。

对任何非零模数和任一互素剩余类，第四项的粗糙性条件下两种符号都能在任意大整数上出现。进而取同一个实际父位置 $n=262144,p=131171,e=0,j=3,t=32768$，有 $m=524288,y=524684$。两张票的四项逐项模 $30030=2\cdot3\cdot5\cdot7\cdot11\cdot13$ 相同。

| $q$ | $m-q$ | $r$ | $s$ | $\lambda(s)$ |
|---:|---:|---:|---:|---:|
| 139597 | 384691 | 385087 | 139201 | −1 |
| 169627 | 354661 | 355057 | 169231 = 229 × 739 | +1 |

ParityExample 已用 Lean 验证这两张票及父位置。因此这些余数不足以逐票恢复符号。多张票的相关统计仍可能提供有效信息。

## 2. 碰撞充分条件

令
$$
D=\{\ell\ {\rm prime}:t<\ell^{12},\ \ell^2\le m\},\quad
B_\ell=\{q\in Q_t:y\equiv q+m\bmod\ell,\ \ell^2\le s\},\quad N_\ell=|B_\ell|.
$$
每张合数票恰好归入一个 $B_\ell$，对应较小的素因子。素数平方只计一次。真素数票不属于任何一类。因此 $\sum_{\ell\in D}N_\ell=T-P$。

任选正权 $v_\ell$ 与整数容量 $k_\ell\ge1$，定义
$$
E_v=\sum_{\ell\in D}v_\ell N_\ell(N_\ell-1),\quad
B=\sum_{\ell\in D}\min(k_\ell,N_\ell),\quad
H_+=\sum_{\ell\in D,\ N_\ell>k_\ell}1/v_\ell .
$$
$E_v$ 按有序对计算同一类中两张不同的票。把超额量 $(N_\ell-k_\ell)_+$ 用 Cauchy–Schwarz 估计得到
$$
(T-P-B)^2\le H_+\sum_{\ell\in D}v_\ell(N_\ell-k_\ell)_+^2\le H_+E_v.
$$
故 **$H_+E_v<(T-B)^2$ 足以推出 $P>0$**。这个判据适用于有限尺度，不要求多解定理。取 $k_\ell=1$，$B$ 就是非空类数，$H_+$ 只涉及至少两张票的类。相关定理为 ParityCapacity 中的 excess_moment、capacity_moment、capacity_gap、capacity_lower 和 repeated_gap。

## 3. 两种可选权重

对 $2\le t\le m\le20t$，令 $H_v=\sum_{\ell\in D}1/v_\ell$。两种权重都有严格验证的上界。常数由 Mertens 第一定理误差常数 $M$ 控制。
 
* 若 $v_\ell=\ell$，则 $H_v\le\log6+[12(1+4M)+\log20]/\log t$。
* 若 $v_\ell=\ell\log(m/\ell)/\log m$，则 $1/v_\ell=1/\ell+(\log\ell/\ell)/\log(m/\ell)$。对第二项按对数尺度分部求和，使用尾部质量上界和 $1-x^{-1}\le\log x$，得到 $H_v\le\log11+[12(1+4M)+2\log20+2(1+2M)]/\log t$。相应积分为 $\int_{1/12}^{1/2}du/[u(1-u)]=\log11$。Lean 中用有限求和避免引入积分误差。

在开头的充分大尺度非例外位置，有 $1000\lfloor\sqrt m\rfloor\le T$，上述两个 $H_v$ 上界分别不超过 1.792 和 2.4。若第一种权满足 $20E_v\le11T^2$，或第二种权满足 $100E_v\le41T^2$，则该位移有 $P\ge T/200>t/(4\cdot10^{14}\log^4t)$。两个碰撞上界都是尚需证明的额外条件。

## 4. 有限检验

Python 3 标准库即可运行以下命令。普通运行模式会核查有理数区间是否足够判别每项比较。请勿使用关闭断言的优化模式。

~~~text
python find_collision.py
python collision_sample.py
~~~

第一段程序寻找两张局部余数碰撞的票，日志为 find_collision.log。第二段程序生成 collision_sample.csv，终端结果见 collision_sample.log。取 $n\in\{262144,262146,262148,1048576,1048578,4194304\}$，在每个 $n$ 的下半中央真实分拆首项列表中等索引间隔选择 24 个，取 $t=\lfloor n/8\rfloor$、两个 $e$ 和所有容许 $j$。共 288 组 $(n,p,e)$、1104 个位移。此为确定性样本，未作随机抽样。

| 判据 | 通过的位移数 | 误差至多 2 时至少一个通过的组数 | 误差至多 6 时至少一个通过的组数 |
|---|---:|---:|---:|
| $v_\ell=\ell$，仅检查 $20E_v\le11T^2$ | 987 | 263 | 288 |
| $v_\ell=\ell\log(m/\ell)/\log m$，仅检查 $100E_v\le41T^2$ | 857 | 233 | 286 |
| $k_\ell=1$ 的有限判据，第一种权 | 1104 | 288 | 288 |
| $k_\ell=1$ 的有限判据，第二种权 | 1104 | 288 | 288 |

前两行所依赖的充分大尺度附加条件 $1000\lfloor\sqrt m\rfloor\le T$ 在这些样本中均未满足，因此前两行不能直接据以判定真票存在。后两行最大的 $H_+E_v/(T-B)^2$ 分别约为 0.95573 和 0.92663。样本中 $T$ 的最小值为 90，$P$ 的最小值为 20。

整数筛法给出最小素因子。第一种权的判据用精确分数。对第二种权，将整数 $a$ 写成 $2^b x$，$1\le x<2$，令 $z=(x-1)/(x+1)$，用 $2\sum_{i=0}^{13}z^{2i+1}/(2i+1)$ 及余项上界 $2z^{29}/[29(1-z^2)]$ 包络 $\log x$。$\log 2$ 用 $z=1/3$ 同法处理。再把权及逆权向外取整到 $10^{-12}$，用整数区间比较。小数列仅作展示。本节为程序检验，不能推论所有位置或极限行为。

## 5. 复制清单与依赖

[PARITY-REUSE-LIST.tsv](PARITY-REUSE-LIST.tsv) 按编译顺序列出 87 个 Lean 源文件以及一份 Apache 2.0 许可，字段依次为 SHA-256、模块相对路径、原工程相对路径。按 module_path 放置文件即可保留导入关系。清单含同题 28 个前置数学模块和 44 个适配自 lixiang90 的 AnalyticNumberTheory-Lean 模块。保留各文件作者注记和 antsrc/LICENSE。Mathlib 由外部提供，使用 Lean 4.36.0 与 Mathlib 提交 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。

本组 15 个 Lean 文件为 ParityCore、ParityCount、ParityPoint、ParityMirror、ParityAxis、ParityResidue、ParityExample、ParityClasses、ParityEnergy、ParityHarmonic、ParityAbel、ParityCapacity、ParityWeight、ParityThreshold、ParityBalance。建议保留同名 .log。检查选项为 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false。63 项 #print axioms 输出仅含 propext、Classical.choice、Quot.sound。复核时以真实编译输出为准。

## English statement and reuse notes

For the 3+P₂ candidates, put $r=y-q$ and $s=m-r$. The three entries $q,m-q,r$ are prime. The fourth entry $s>1$ has at most two prime factors counted with multiplicity and all its prime divisors satisfy $\ell^{12}>t$. Define $P$ as the number of candidates with prime $s$, $T$ as the total number of candidates, and $S$ as the sum of the Liouville signs of $s$. The identity $2P=T-S$ and its real-weighted analogue hold at every scale. At cutoff zero, positivity of the sum of the seven deficits is equivalent to the original pointwise conclusion. Assuming positivity alone would simply restate the required existence.

For arbitrary capacities $k_\ell\ge1$ and positive weights $v_\ell$, the preceding finite criterion $H_+E_v<(T-B)^2$ guarantees at least one true prime label. It follows by partitioning composite candidates by their smaller prime factor, including prime squares exactly once, and applying Cauchy–Schwarz to the excesses over the assigned capacities. No asymptotic estimate is needed for this implication.

For every fixed natural $A$, all sufficiently large integer scales $t$ have a common exceptional set of parent positions of cardinality at most $\min(t^2,|\mathrm{actual}(t)|)/(\log t)^A$. Here actual counts even $8t\le n<10t$ and central labels $p$ such that $p,n-p$ are prime. For all central positions outside this exceptional set, both $e=0,1$ and every $j=0,\ldots,6$ satisfying $3\mid m$ or $m\equiv y\bmod3$ are covered simultaneously. Either additional off-diagonal estimate in Section 3 would yield at least $T/200$ true prime labels for the corresponding target. **No general bound of either kind has yet been established.** The exceptional set also remains.

The two Python scripts require only the standard library. Their 1104 deterministic sample cases pass the finite capacity test with both weights. Integer and rational interval comparisons are used, and no finite computation is used in the Lean asymptotic proofs. The accompanying TSV lists the transitive Lean sources and license in build order. Preserve the Apache 2.0 license and attribution for the adapted analysis library.
