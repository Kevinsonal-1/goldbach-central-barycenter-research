# 同一保留集合中所有小模数的近邻搭档 / Nearby partners for every small modulus

[LocalPartners.lean](source/LocalPartners.lean) imports [PartnerCore](source/PartnerCore.lean). All names below are under Barycenter.PartnerCore. The same [continuation rules](INTERVAL-LAUNCH.md) apply.

## 中文

**short_primes**　任取固定自然数 $a,b,v,B,C,D$，记 $L=\log t$。对每个充分大的 $t$，在 $(16t,17t]$ 的全部素数中，可保留比例至少 $1-L^{-a}$ 的同一个集合 $Q$。此集合在指定标签、模数之前选定。对每个 $p\in Q$ 和每个 $1\le d\le L^b$，在 $Q$ 中都至少有

$$\frac{t}{2^{27}L^{a+3b+12}}$$

个不同于 $p$ 的搭档 $s$，满足 $s\equiv p\pmod d$ 且 $|s-p|<t/L^b$。搭档可以随模数改变。每个搭档给出不同的偶数 $n=p+s$，因此 $|n-2p|<t/L^b$。

**parallel_pairs**　每个这样的 $n$ 和每个分支 $e\in\{0,1\}$ 都至少有 $t/(2^{21}L^8)$ 个不同的正距离 $x$。令

$$m=2(n+e),\quad q=2p+e+x,\quad z=2p+e-x.$$

四项 $q,z,m-q,m-z$ 是**两两不同**的中央素数。$q+z=4p+2e$，且

$$|(m-q)-z|=|(m-z)-q|=2|s-p|,\qquad m-q\equiv z,\quad m-z\equiv q\pmod{2d}.$$

同一距离也适用于互补父标签 $s$。四项均为可继续的标签。后续两个子半行共用可编辑模板，每个保留标签可逐步选择误差至多 2 的 $3+P_2$ 或误差至多 $S/(\log S)^v+2$ 的四真素数模式，$S$ 为当步尺度。

**short_partners** 允许任意素数子集 $P\subseteq (16t,17t]$，删除上界为 $t/L^a$，搭档数下界的对数指数改为 $a+3b+10$。**short_progression** 可先限制在 $(u,u+h]$ 中给定的既约余类，满足 $16t\le u$、$u+h\le17t$、$hL^k\ge t$、初始模数至多 $L^k$。此时仍只删去至多 $L^{-a}$ 的比例，搭档数下界的指数为 $a+2k+3b+12$。

**simultaneous** 证明一个通用的共同筛选结论。对不超过 $L^b$ 个任意给定、可以重叠的集合，存在同一个 $Q\subseteq P$，删去至多 $t/L^a$ 个点。对每个指定集合 $A$，其交集 $Q\cap A$ 内每点有至少 $t/(2^{27}L^{a+b+9})$ 个精确搭档。每次删去低度点时，把它记入使其被删除的一个集合。对每种记录单独作二阶矩估计，再相加控制总删除数。把分段和同余类合并作为约束集合，就能同时处理所有小模数。

**边界**　保留集合仍有例外。允许按模数选择搭档，不能据此指定整行 $n$ 或保证此后每步都有常数误差的四真素数解。

## English

**short_primes** fixes natural numbers $a,b,v,B,C,D$ and writes $L=\log t$. For all sufficiently large $t$, a single set $Q$ retains at least a fraction $1-L^{-a}$ of the primes in $(16t,17t]$. Choose it before the label and modulus. For every $p\in Q$ and every $1\le d\le L^b$, there are at least $t/(2^{27}L^{a+3b+12})$ different partners $s\ne p$ in the same $Q$ with $s\equiv p\pmod d$ and $|s-p|<t/L^b$. The partner may depend on $d$. Each gives a different row $n=p+s$ with $|n-2p|<t/L^b$.

For every such pair and each branch $e=0,1$, at least $t/(2^{21}L^8)$ different positive distances $x$ work. Write $m=2(n+e)$, $q=2p+e+x$ and $z=2p+e-x$. Lemma **parallel_pairs** proves that the four central primes $q,z,m-q,m-z$ are pairwise distinct. Their first sum is $q+z=4p+2e$. Each pair $(m-q,z)$ and $(m-z,q)$ has gap $2|s-p|$ and lies in one residue class modulo $2d$. The reflected parent $s$ uses the same distance. All four entries are retained for continuation. The two child half rows share a template. At each later scale $S$, every retained label may use $3+P_2$ with error at most 2 or four primes with error at most $S/(\log S)^v+2$.

**short_partners** takes an arbitrary subset $P$ of the primes in the slice, allows at most $t/L^a$ deletions and uses exponent $a+3b+10$ in the partner count. **short_progression** first restricts to a reduced residue class in $(u,u+h]$ with $16t\le u$, $u+h\le17t$, $hL^k\ge t$ and initial modulus at most $L^k$. The deletion fraction is at most $L^{-a}$ and the exponent is $a+2k+3b+12$.

**simultaneous** handles any family of at most $L^b$ sets, including overlapping ones. A common $Q\subseteq P$ with at most $t/L^a$ deletions gives every vertex of $Q\cap A$ at least $t/(2^{27} L^{a+b+9})$ exact partners in that intersection for every specified $A$. Each low-degree deletion is charged to a set witnessing its removal. Separate second-moment bounds for these charges control the total loss. Choosing the sets by short intervals and residue classes gives the simultaneous modulus result.

The retained set may have exceptions. The row $n$ still depends on the chosen partner. Exact four-prime transfer is guaranteed at the first step.
