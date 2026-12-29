# 双父素数的位移矩阵归约 / Shifted matrix reduction for prime parents

## 中文

本组是**条件定理**。`MaskResult.lean` 的 `Barycenter.ShiftMatrix.prime_rows` 已在 Lean 中核验，唯一额外分析假设是下面给出的有限和估计 `Forecast`。本文没有证明该估计最终成立。已有无条件正比例行结果另见 [DUAL.md](DUAL.md)，无条件单父素数结果见 [BOOST.md](BOOST.md)。

给定自然数 $A$，取 $a=A+3$、$B=8a+400$。对充分大的整数 $t$，假设对全部满足
$$
 (\log t)^{2(B+6)}\le v\le (\log t)^{2(B+6)+2}
$$
的自然数 $v$ 均有下面的矩阵估计。此时，除至多 $t/(\log t)^A$ 行外，每个满足 $35t\le 4n\le36t$ 的偶数 $n$ 都存在同一 $j\in\{2,3,4\}$。对每个 $e\in\{0,1\}$ 至少有 $t/(C\log^3t)$ 个不同的 $p$ 满足

- $p$ 和 $n-p$ 均为素数，$n/2<p\le 3n/4$。
- 对 $m=2n+2e$、$y=4p+2e+2j-6$，有 $y>m$、$y\equiv m\pmod 3$ 且 $|y-(4p+2e)|\le2$。同余见 `MaskLane.lean` 中的局部条件及 `lane_clean` 的构造。
- 至少 $W(m)t/(8\cdot10^9\log^4 t)$ 个 $q$ 使得 $r=y-q$ 且 $q,m-q,r,m-r$ 为两两互异的中央真素数。计数按有序的 $q$。$W(m)=\max(1,\rho(m)^2/H)$，$\rho(m)=\exp(\sum_{\ell\mid m,\ \ell\ \mathrm{prime}}1/\ell)$，$H$ 为 `RowEight.Boost.allowance`。$C=$ `ShiftMatrix.cost` 为正绝对常数。
- `Child n e p` 和 `Child n e (n-p)` 成立，且 `Parity.T` 与 `Parity.S` 之差至少为上面 $q$ 数下界的两倍。两分支共用偏移 $2j-6$，允许选出不同的标签集合。

### 尚未证明的输入

记 $P(v)=\prod_{\ell\le v,\ \ell\ \mathrm{prime}}\ell$，$V(v)=\prod_{\ell\mid P(v)}(1-1/\ell)$，$\Delta_v(x)=1_{(x,P(v))=1}-V(v)1_{x\ \mathrm{prime}}\log x$。令 $n,n'\in[8t,9t]$，$p\in[4t,6t]$，$h\in[10t,13t]$，端点均计入。对给定谓词 $Q$ 设
$$
 K_h(n,p)=1_{n<2p}1_{Q(n-p)}\Delta_v(2n+h-4p).
$$
`Forecast Q t a` 要求上述 $v$ 范围内
$$
 \sum_h\sum_n\sum_{n'}\left|\sum_p K_h(n,p)\overline{K_h(n',p)}\right|
 \le t^2(1024000t/(\log t)^B)^2.
$$
`prime_rows` 取 $Q=\mathrm{Prime}$。`predicate_rows` 允许任何包含所有素数的谓词，`limited_rows` 取 $Q(s)=(s>1\land\Omega(s)\le k)$，其中 $k\ge1$。各自需要对应的估计。

### 证明衔接

1. `MaskKernel` 展开矩阵乘以其共轭转置后的二次型，`MaskSlice` 与 `MaskShift` 用 $h=q+6-2j$ 和柯西不等式控制全部切片的总误差。内层只涉及补标签谓词和粗筛权与真素数权之差。
2. `MaskRect` 将这个总误差代回真实筛权计数，保留 $W(m)$ 的局部增益。`MaskLane` 与 `MaskSum` 用模 3 分类及单射把总量精确重排为逐行计数。
3. `MaskBase` 从无条件二元哥德巴赫平均定理取得多数行的真双父素数候选。`MaskReject` 对任意低计数行集套用矩形估计，得到例外行上界。
4. `MaskPower` 与 `MaskIncoming` 利用九个线性式的二阶矩消去 $\rho(m)^4$，给出不同父标签的下界。`MaskWitness` 排除坐标碰撞并给出奇偶差额。

`RowSpectrum.spectrum_rows` 对指定行集的频谱提出条件。这里的额外条件放在位移矩阵上，允许例外行集有任意频谱。两条条件的强弱关系尚未比较。

## English

The Lean theorem `Barycenter.ShiftMatrix.prime_rows` is conditional on the displayed matrix estimate, with $Q=\mathrm{Prime}$. For every fixed natural $A$, at every sufficiently large scale $t$ satisfying that estimate for all indicated integer $v$, all but at most $t/(\log t)^A$ even rows in $35t\le4n\le36t$ have the following property. One shift $2j-6\in\{-2,0,2\}$ works in both branches. For each branch separately there are at least $t/(C\log^3t)$ distinct prime labels $p$ with prime complement $n-p$ and $n/2<p\le3n/4$. Each label has at least $W(m)t/(8\cdot10^9\log^4 t)$ ordered choices of $q$ for which $r=y-q$ and all four child primes are distinct and central. Both the label and its reflection satisfy the child assertion. The two branches may select different labels. This result leaves the displayed estimate open, and gives no uniform guarantee for every prescribed parent.

The reduction uses the averaged absolute entries of the row Gram matrices. It imposes no Fourier hypothesis on an exceptional set of rows. The residue decomposition, weighted lower bound, binary mean theorem and nine-form upper sieve are applied after the matrix step. `predicate_rows` accepts any predicate containing all primes, with the corresponding matrix hypothesis. `limited_rows` is the specialization to at most $k$ prime factors counted with multiplicity.


## Reproduction

See [instructions](README.md#reproduction), [MaskResult](source/MaskResult.lean) and [build order](order.json).
