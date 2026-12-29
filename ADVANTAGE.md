# 连续区间与任意固定的平方根匹配优势 / Consecutive intervals and square-root gains

[Advantage.lean](source/Advantage.lean) imports [Pad.lean](source/Pad.lean). Names are in Barycenter.Advantage. The inherited transfer conditions are described in [Shadow and Pad](SHADOW.md).

## 中文

**consecutive** 给出一个无条件的连续区间结论。设 $t=\lfloor n/8\rfloor$，$u=D(t)$，$H=H(t)$。其中 $D$ 是 **growth**，$H$ 是 **depth**。对于每个充分大的偶数 $n$，可以先选择一个中心半行 $i\in[4t,5t)$，满足

$$|n-2i|(\log n)^u\le n.$$

此后，任给无限二进制目标串 $E$，可以选择一条串 $\sigma$ 同时满足以下各项。

* 前 $H$ 位完全相同。对每个 $k\ge u$，前 $k$ 位的匹配数 $m_k$ 满足 $2m_k\ge k+\sqrt{uk}$。
* 对每个满足 $|j-i|\le 2^H$ 的自然数 $j$，同一条 $\sigma$ 从实际偶数 $2j$ 出发都能永久延续。所有长度 $H$ 的初始位串均可指定，后续延续可因初始位串而异。
* 第 $k$ 层尺度 $s=2^k t$，半行按 $v\mapsto2v+\sigma_k$ 演化。每个路径半行及其半径 $(\log s)^u$ 内的半行保留至少 $s/(32\log^2s)$ 个中央真素数标签，保留比例至少 $1-(\log s)^{-5}$。连接相邻保护区的每条允许边，对每个保留的父标签和每个合法位移，有严格超过 $s/(4\cdot10^{12}\log^4s)$ 个可继续的不同 $q$。每一步可选取距目标至多 2 的响应。第四项为大于 1 且按重数计至多有两个素因子的整数。

**growth_mono**、**growth_unbounded** 和 **depth_large** 证明 $D(t)$ 单调且趋于无穷。对每个固定自然数 $A$，充分大时 $(\log t)^A<2^{H(t)}$。这里的对角选取没有给出有效增长速度。不能据此声称存在固定幂次的 $t$ 级下界。

### 固定参数与证明方法

**advantage**、**near** 固定自然数 $a,b,c,d,r$，其中 $c\ge1$。每个充分大尺度 $t$ 至多有 $t/(\log t)^a$ 个例外半行。其余半行都满足 **wins**。对每个 $2^h\le(\log t)^b$ 和每条目标串，存在一条首 $h$ 位全等、每个 $k\ge c$ 满足 $2m_k\ge k+\sqrt{ck}$ 的路径。该路径可供半径 $(\log t)^d$ 内所有半行同时使用，按 Pad 规则再修改至多 $r$ 个连续位段也保持传递保证。匹配下界针对额外修改前的路径。

构造中先强制匹配至少 $64c$ 位。令 $C=4c$，$x=2m_k+2C-k$。后续以

$$R=\max(0,x^2-Ck)^{8C}$$

控制例外树的代价。**power_step** 和 **reserve_step** 证明两种下一位对应的 $R$ 的平均数至少是当前值。与例外树的代价不等式结合，可以选择一支保留严格余量，并保持 $x\ge0$。当 $k\ge64c$ 时，这给出所需的匹配下界。将五个参数一起按尺度缓慢增加，得到 **unbounded** 和 **consecutive**。

**边界**　目标串可以任意给定，延续串允许与其不同。中心偶数可以靠近 $n$，没有证明中心可以固定为 $n$。以上结论保留 $3+P_2$，未证明四真素数原题。

## English

**consecutive** is unconditional. For each sufficiently large even $n$, put $t=\lfloor n/8\rfloor$, $u=D(t)$ and $H=H(t)$, using **growth** and **depth**. Choose $i\in[4t,5t)$ with $|n-2i|(\log n)^u\le n$ before the target is given. For every infinite binary target $E$ there is a path $\sigma$ matching its first $H$ bits exactly. At every $k\ge u$, its number $m_k$ of matches in the first $k$ positions satisfies $2m_k\ge k+\sqrt{uk}$.

The same path lasts forever from every even row $2j$ with $|j-i|\le2^H$. Every length-$H$ prefix is possible, with the continuation allowed to depend on that prefix. At level $k$ the scale is $s=2^kt$ and the half row evolves by $v\mapsto 2v+\sigma_k$. Each half row within $(\log s)^u$ of the path retains at least $s/(32\log^2s)$ central prime-pair labels and a fraction at least $1-(\log s)^{-5}$. Edges connecting consecutive protected regions have strictly more than $s/(4\cdot10^{12}\log^4s)$ continuing choices per retained label and legal shift. Responses within 2 are available. The fourth term is greater than 1 and has at most two prime factors counted with multiplicity.

**growth_mono**, **growth_unbounded** and **depth_large** give a nondecreasing $D(t)$ tending to infinity and $(\log t)^A<2^{H(t)}$ eventually for every fixed natural $A$. This diagonal choice is ineffective. It supplies no claimed lower bound by a fixed positive power of $t$.

**advantage** and **near** use fixed natural parameters $a,b,c,d,r$ with $c\ge1$. At most $t/(\log t)^a$ half rows are exceptional at each sufficiently large scale. For each other half row, every $2^h\le(\log t)^b$ and every target admit a path agreeing on the first $h$ bits with $2m_k\ge k+\sqrt{ck}$ at every $k\ge c$. The same path covers starting half rows within $(\log t)^d$. Up to $r$ further block changes under the Pad rules preserve the transfer guarantees. The match bound applies before these further edits.

The construction forces at least $64c$ initial matches. With $C=4c$ and $x=2m_k+2C-k$, the reserve is $R=\max(0,x^2-Ck)^{8C}$. Lemmas **power_step** and **reserve_step** give a mean successor reserve at least as large as the current one. This makes it possible to keep the exceptional cost strictly below the reserve while maintaining $x\ge0$. For $k\ge64c$ the desired bound follows. A common slowly growing choice of all five parameters yields **unbounded** and **consecutive**.

The resulting path can differ from the given target. The nearby centre need not be $n$ itself. These are $3+P_2$ results and do not establish the original four-prime statement.
