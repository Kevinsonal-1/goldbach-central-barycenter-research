# 指定首标签后再选窗口 / Choosing a window after the first label

[MovingWindows.lean](source/MovingWindows.lean) imports [LocalPartners](source/LocalPartners.lean). The local names are in Barycenter.PartnerCore.

## 中文

**all_primes**　任取固定自然数 $a,b,v,B,C,D$，令 $t$ 足够大，$L=\log t$，$P$ 为 $(16t,17t]$ 内所有素数。可以先选择一个集合 $Q\subseteq P$，保留比例至少 $1-L^{-a}$。然后对每个 $p\in Q$、每个整数 $1\le d\le L^b$，在 $p$ 的**左右两侧分别**至少有

$$\frac{t}{2^{27}L^{a+3b+16}}$$

个不同的素数搭档 $s\in P$，同时满足 $s\equiv p\pmod d$ 和 $0<|s-p|<t/L^{b+1}$。此外，可在指定 $p,d$ 后再任取自然数端点的区间 $[u,u+h]$，只需 $u\le p\le u+h$ 且 $hL^b\ge t$。该区间内至少有同样多的合格搭档。区间可从 $p$ 开始或在 $p$ 结束，整组结论只用同一个 $Q$。

每个搭档给出偶数行 $n=p+s$。对两个分支 $e=0,1$，各有至少 $t/(2^{21}L^8)$ 个正距离 $x$。取 $m=2n+2e$、$q=2p+e+x$、$z=2p+e-x$，则 $q,z,m-q,m-z$ 是两两不同的中央素数，$q+z=4p+2e$，两组互补配对的差均为 $2|p-s|$。四个标签均可按[共同模板](INTERVAL-LAUNCH.md)永久延续，后续每步可选误差至多 2 的 $3+P_2$ 或误差至多 $S/(\log S)^v+2$ 的四真素数模式，$S$ 为当步尺度。

**moving_windows** 对任意 $P\subseteq (16t,17t]$ 中的素数成立，删去的点数至多 $t/L^a$，搭档数下界的对数指数改为 $a+3b+14$。**two_sides** 将方向和窗口分开，距离界为 $t/L^b$，搭档数下界的对数指数为 $a+3b+11$。

证明将 PartnerCore 的对称关系沿素数大小分成两个方向。在任意子集中，包含对角线时每个方向的边数至少为总有序边数的一半。若某个方向的搭档不足，所有这种点组成的子集就会受到二阶矩上界限制。把两个方向、各个分段和同余类的损失相加，得到统一的例外集合。所选区间至少有一侧可供放入长度达到区间一半的邻域，故能容纳该侧的全部近邻搭档。

**边界**　搭档在 $P$ 中，可能落在 $Q$ 外。有限集合 $Q$ 的最小、最大元素不能同时在 $Q$ 内拥有左右搭档。若需搭档也在同一个保留集合内，可用 [LocalPartners](LOCAL-PARTNERS.md) 的无方向结论。这里仍有例外首标签，偶数行不能任意指定。

## English

**all_primes** fixes natural numbers $a,b,v,B,C,D$. For each sufficiently large $t$, put $L=\log t$ and take all primes $P$ in $(16t,17t]$. One set $Q\subseteq P$ retains at least a fraction $1-L^{-a}$. For each $p\in Q$ and every $1\le d\le L^b$ there are at least $t/(2^{27}L^{a+3b+16})$ different prime partners $s\in P$ on each side of $p$, satisfying $s\equiv p\pmod d$ and $0<|s-p|<t/L^{b+1}$. After choosing $p,d$, choose any interval $[u,u+h]$ with natural endpoints containing $p$ and $hL^b\ge t$. The same lower bound holds inside that interval, even if $p$ is an endpoint.

Every partner gives an even row $n=p+s$. For each branch $e=0,1$ at least $t/(2^{21}L^8)$ positive distances $x$ work. With $m=2n+2e$, $q=2p+e+x$, $z=2p+e-x$, the four central primes $q,z,m-q,m-z$ are pairwise distinct. They satisfy $q+z=4p+2e$. The pairs $(m-q,z)$ and $(m-z,q)$ have common gap $2|p-s|$. All entries admit permanent continuation using the [shared template](INTERVAL-LAUNCH.md), with $3+P_2$ at error at most 2 or four primes at error at most $S/(\log S)^v+2$ at continuation scale $S$.

**moving_windows** takes an arbitrary subset of the primes in the slice. It permits at most $t/L^a$ deletions and uses exponent $a+3b+14$ in the partner count. **two_sides** separates the directional statement from the windows, with distance bound $t/L^b$ and exponent $a+3b+11$.

In every subset, the two directions of the symmetric relation carry at least half the total ordered edge count each when loops are included. The second moment bounds the size of the subset lacking partners in either chosen direction. Summing losses over both directions and all interval and congruence cells gives a common exceptional set. At least one side of a moving window extends half its length from $p$.

The partners belong to $P$ and may fall outside $Q$. The smallest and largest points of a finite $Q$ cannot both have partners on each side in $Q$. The [undirected result](LOCAL-PARTNERS.md) keeps partners inside the surviving set. Exceptional initial labels remain and the even row still depends on the partner.
