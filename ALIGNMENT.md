# 任意目标串的逐前缀逼近 / Prefixwise approximation of arbitrary binary targets

[Alignment.lean](source/Alignment.lean) imports [Pad.lean](source/Pad.lean). Names are in Barycenter.Alignment. For the inherited prime-label conditions see [Shadow and Pad](SHADOW.md).

## 中文

这里的目标串可以事先任意指定。我们能保证另一条永久有效的路径在每个前缀都与它有足够多的相同位。两条串可能不同。

### 首段完全相同

**shadow_near**　任取固定自然数 $a,b,c$。对每个充分大的偶数 $n$，设 $t=\lfloor n/8\rfloor$，在 $4t\le i<5t$ 中存在一个半行，满足 $|n-2i|(\log n)^a\le n$。此半行在选择目标串之前就已确定。对每个满足 $2^h\le(\log t)^b$ 的 $h$ 和每条无限二进制目标串 $E$，可选择一条无限二进制串 $\sigma$，满足如下条件。

* 前 $h$ 位与 $E$ 完全相同。对所有 $k\ge h$，令 $g=k-h$，在位置 $h,\ldots,k-1$ 上与 $E$ 相同的位数 $r$ 严格满足 $2r+1>g+\sqrt g$。同一条串同时满足全部前缀的要求。
* 此串适用于每个满足 $|i-j|\le(\log t)^c$ 的起始半行 $j$。第 $k$ 层的尺度为 $s=2^kt$，半行从 $j$ 开始按 $u\mapsto2u+\sigma_k$ 演化。此路径上每一层均有可继承的中央真素数标签。实际偶数行是半行的两倍。
* **secure** 和 **strongZone** 延续 Pad 的全部保证。距相应路径半行至多 $(\log s)^c$ 的半行保留至少 $s/(32\log^2 s)$ 个标签，保留比例至少 $1-(\log s)^{-5}$。对连接相邻两层受保护区域的边、每个保留标签及每个合法位移，都有严格超过 $s/(4\cdot 10^{12}\log^4 s)$ 个可继续的 $q$。可逐步选取距目标至多 2 的响应。第四项允许按重数计至多两个素因子。

### 任意可编辑位置和任意目标

**all_targets**　对任意固定自然数 $a,b,c,d$，在每个充分大的尺度 $t$，至多 $t/(\log t)^a$ 个起始半行例外。其余每个 $i\in[4t,5t)$ 均满足 **aligned**。任给一个位置集合 $M$，若对所有 $k$ 都有 $2^{|M\cap[0,k)|}\le(\log(2^kt))^b$，则对每条目标串 $E$ 可选择一个模板。模板在 $M$ 中的位可同时任意改写。对每条改写后的串，在每个前缀中仅统计 $M$ 以外的位置，其位数 $g$ 和匹配数 $r$ 仍满足 $2r+1>g+\sqrt g$。此外还可按 Pad 的规则追加至多 $d$ 段修改，保留路径和邻域保证。额外修改后不再主张上述匹配数不变。**every_even_near** 给出每个充分大偶数附近的同一性质。

**nonanticipating** 证明构造模板时，第 $k$ 位只使用目标串的前 $k+1$ 位。该构造仍用到无限深度的数学判定，没有给出有限时间的计算算法。

证明使用 $C(g,r)=(2r+1-g)^2-g$。下一步匹配和失配时的两个 $C$ 的平均值恰好为当前的 $C$。与例外树中两支的平均代价上界结合，能逐步选择一支使代价始终低于容量。在自由位置保留两支。容量严格为正，且 $2r+1-g$ 从 1 出发每次至多下降 1，所以它永不穿过零。

**范围**　以上均为无条件的 $3+P_2$ 结论。没有证明任意指定串本身有效，也没有消去起始例外行或证明四真素数原题。

## English

**shadow_near** fixes natural parameters $a,b,c$. For every sufficiently large even $n$ put $t=\lfloor n/8\rfloor$. There exists $4t\le i<5t$ with $|n-2i|(\log n)^a\le n$. This half row is chosen before the target. For every $h$ with $2^h\le(\log t)^b$ and every infinite binary target $E$, there exists one binary path $\sigma$ agreeing exactly on its first $h$ bits. Simultaneously at every $k\ge h$, the number $r$ of matching bits in $[h,k)$ satisfies $2r+1>g+\sqrt g$ for $g=k-h$.

All starting half rows $j$ with $|j-i|\le(\log t)^c$ use this same path. At level $k$, the scale is $s=2^kt$ and the half row evolves by $u\mapsto 2u+\sigma_k$. The actual even row is $2u$. The inherited **secure** and **strongZone** conditions retain at least $s/(32\log^2 s)$ central prime-pair labels and a fraction at least $1-(\log s)^{-5}$ throughout the protected radius $(\log s)^c$. Edges between consecutive protected neighbourhoods have strictly more than $s/(4\cdot10^{12}\log^4s)$ continuing choices of $q$ per retained parent and legal shift. A response within 2 of the target is available at each step.

**all_targets** fixes $a,b,c,d$. For all large $t$, at most $t/(\log t)^a$ starting half rows are exceptional. For every other $i\in[4t,5t)$, take any mask $M$ satisfying $2^{|M\cap[0,k)|}\le(\log(2^kt))^b$ at every $k$, and any target $E$. A common template permits all simultaneous assignments to the masked bits. Count only unmasked positions in each prefix. Their number $g$ and matches $r$ satisfy $2r+1>g+\sqrt g$. Up to $d$ further block edits in the sense of Pad preserve the path and neighbourhood guarantees. The match bound applies before those extra edits. **every_even_near** gives the corresponding nearby half row for each sufficiently large even number.

**nonanticipating** shows that the template bit at time $k$ uses only the first $k+1$ target bits. The construction still tests an infinite-depth mathematical condition and does not give a finite running time.

The two successor values of $C(g,r)=(2r+1-g)^2-g$ for a match and a mismatch have mean $C(g,r)$. The exceptional tree's cost has the opposite one-step inequality. Choosing one branch keeps the cost below the capacity, while at a masked position both branches are retained. Positivity of $C$ prevents $2r+1-g$ from crossing zero.

These unconditional results permit a fourth term with at most two prime factors counted with multiplicity. They leave exceptional starting rows, allow a path distinct from the target and do not establish the original four-prime statement.
