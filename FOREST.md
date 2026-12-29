# 可延续前缀的密度 / Density of extendible prefixes

[ForestRoots](source/ForestRoots.lean) 的两个定理使用同一个 [covers](source/ForestCover.lean) 定义。半行 $i$ 表示偶数 $2i$。位 $e$ 将半行换成 $2i+e$。位串的前缀和给定深度上的后继半行一一对应。唯一性由 `prefix_unique` 核验。

给定非负整数 $a,b,r$，充分大时在 $4t\le i<5t$ 排除至多 $t/\log^r t$ 个根。每个其余根具有下面的保证。

1. 每个深度 $k$ 都有 $W_k\subseteq[2^k i,2^k(i+1))$，且 $2(2^k-|W_k|)\log^a t\le 2^k$。集合先于下面的选择而定。
2. 任取 $j\in W_k$。从第 $k$ 步重新计数，选择掩码 $M$，要求每个 $u$ 都满足 $2^{|M\cap[0,u)|}\le\log^b(2^{k+u}t)$。再给任何二进制目标串 $E$。
3. 存在后缀模板。掩码内各位可以任写，其余位置遵守模板。每个这样的后缀都能接到 $j$ 所确定的前缀上。如果前 $u$ 位中掩码以外共有 $g$ 位，它们中与目标相符的共有 $h$ 位，则 $2h+1>g+\sqrt{g}$。

**无条件**的 `either_mode` 还固定 $v,c,d$。所选完整位串满足 `reliable`，容许 [changes](source/Pad.lean) 定义的块修改以及距离至多 $\log^c t$ 的邻近半行，之后按 [twoModes](source/PrimeRoutes.lean) 选择模式。一种保留误差 2，第四项可以是半素数。另一种保留四个真素数，误差上界随尺度增长。

**有条件**的 `from_interval_estimate` 接受 [外部估计](TRANSFER.md)，得到 [unbroken](source/ExactFlowPath.lean) 所定义的全程四真素数、误差至多 2 的路径。此处没有附带上段关于块修改和邻近半行的断言。

## English

Fix the parameters before the scale. Except for at most $t/\log^r t$ starting half-rows in $[4t,5t)$, every depth $k$ retains at least a fraction $1-1/(2\log^a t)$ of its possible binary prefixes. Select a retained endpoint first, then a suffix mask and an arbitrary target. The mask budget and matching inequality above concern the suffix alone. A template is selected after these data. Every suffix following it outside the mask can be appended to that prefix.

The unconditional theorem supports the two different relaxations, neighboring roots and specified block edits. The conditional theorem uses the interval estimate to retain four primes and error at most two throughout. Neither assertion allows arbitrary infinite prescribed digits. A single entirely excluded row is compatible with the asymptotic bounds. For simultaneous assignments of outputs, see [Fresh routes](FRESH-ROUTES.md), whose quantifier order differs.
