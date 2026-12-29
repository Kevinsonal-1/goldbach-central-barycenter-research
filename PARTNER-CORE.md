# 任意素数子集内的精确首步搭档 / Exact first-step partners in arbitrary prime subsets

[PartnerCore.lean](source/PartnerCore.lean) imports [IntervalOffsets](source/IntervalOffsets.lean). The first-step statements and the shared continuation template are defined in [IntervalLaunch](source/IntervalLaunch.lean). Names below are in Barycenter.PartnerCore.

## 中文

**partner_core**　任取固定的自然数 $a,v,B,C,D$，写 $L=\log t$。对每个充分大的 $t$，在 $(16t,17t]$ 中任意选一个素数子集 $P$。存在 $Q\subseteq P$，满足

$$|P\setminus Q|\le t/L^a.$$

每个 $p\in Q$ 在**同一个保留集合** $Q$ 中有至少 $t/(2^{27} L^{a+9})$ 个不同于自身的搭档 $s$。每个搭档都满足 **connection**，且此关系对称。若 $P$ 很小，该绝对例外界允许 $Q$ 为空。

* $n=p+s$ 是偶数，$p,s$ 均居中央。每个分支 $e=0,1$ 都可以独立选择至少 $t/(2^{21}L^8)$ 个不同的正距离 $x$。
* 写 $m=2n+2e$，$q=2p+e+x$，$z=2p+e-x$。则 $q,z$ 不同且均在中央，$q+z=4p+2e$。$q,z,m-q,m-z$ 均为真素数且都在可继续的标签集合中。换用父标签 $s$ 时同一距离也成立。
* [共同模板规则](INTERVAL-LAUNCH.md) 从两个子半行 $n,n+1$ 和子尺度 $8t$ 出发。对于同一行的所有保留标签，每步可以独立切换模式。模式一给出误差至多 2 的 $3+P_2$，模式二给出四真素数及误差至多 $S/(\log S)^v+2$，其中 $S$ 是当步尺度。$B,C,D$ 分别控制掩码宽度、保护半径及后续可改写的连续位段数。

**progression_core**　额外固定自然数 $b$。若 $16t\le u$、$u+h\le17t$、$hL^b\ge t$、$1\le d\le L^b$ 且 $(r,d)=1$，令 $P$ 为 $(u,u+h]$ 中模 $d$ 同余于 $r$ 的素数。此时可保证删去至多 $|P|/L^a$ 个点，每个保留点在同一个 $Q$ 中的搭档数下界改为 $t/(2^{27}L^{a+2b+11})$。每个搭档的距离数下界不变。不同窗口的 $Q$ 可以不同。

证明对每个候选素数记录两个分支上的距离集合，取它们的直积。**square_count** 和 **hereditary** 用二阶矩控制任意子集中公共距离足够多的有序对。**prune** 逐个移去当前搭档不足的点。每次移去至多损失两倍当前度数的有序对，因此移去的点若太多，就会与其自身的二阶矩下界矛盾。随后删除不适于永久延续的搭档。固定分支后投影到一个距离坐标，再利用正负方向上距离到子标签的单射，控制最后的损失。

**边界**　可以任意指定素数集合，仍可能有例外首标签。$n$ 随搭档改变，不能据此覆盖每个指定偶数。零误差四真素数的保证在首步。

## English

**partner_core** fixes natural numbers $a,v,B,C,D$ and writes $L=\log t$. For every sufficiently large $t$, choose any subset $P$ of the primes in $(16t,17t]$. There exists $Q\subseteq P$ with $|P\setminus Q|\le t/L^a$. Every $p\in Q$ has at least $t/(2^{27}L^{a+9})$ distinct partners $s\ne p$ in the same $Q$. The relation **connection** is symmetric. The absolute exception bound permits an empty $Q$ for small $P$.

For each partner, $p,s$ are central primes on $n=p+s$. Each branch $e=0,1$ independently admits at least $t/(2^{21}L^8)$ different positive distances $x$. With $m=2n+2e$, the distinct central entries $q=2p+e+x$ and $z=2p+e-x$ satisfy $q+z=4p+2e$. All four entries $q,z,m-q,m-z$ are prime and retained for continuation. The same distance works for the reflected parent $s$.

The [shared template](INTERVAL-LAUNCH.md) starts from both child half rows $n,n+1$ at scale $8t$. Each retained label can follow arbitrary mode choices. At continuation scale $S$ the alternatives are $3+P_2$ with error at most 2 and four primes with error at most $S/(\log S)^v+2$. Parameters $B,C,D$ control the mask width, neighbourhood radius and additional block edits.

**progression_core** also fixes $b$. For $16t\le u$, $u+h\le17t$, $hL^b\ge t$, $1\le d\le L^b$ and $\gcd(r,d)=1$, take the primes in $(u,u+h]$ congruent to $r$ modulo $d$. One can delete at most $|P|/L^a$ points and guarantee at least $t/(2^{27}L^{a+2b+11})$ partners within the same retained set. The distance count per branch remains unchanged. Retained sets may vary across windows.

The proof uses a second moment of the two-branch distance rectangles in every subset. Removing a vertex of low current degree loses at most twice that degree in ordered pairs. If too many vertices were removed, their own second-moment lower bound would be violated. Exceptional continuation rows are then discarded. The two injections from a single distance to the two child labels control the remaining loss.

The first labels may still have exceptions. Varying the partner also varies the even row. Exact four-prime transfer is guaranteed at the initial step.
