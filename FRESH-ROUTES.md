# 永久路径中各次输出互不重复 / Globally disjoint outputs along infinite routes

[FreshRoutes.lean](source/FreshRoutes.lean) imports [DisjointReplies.lean](source/DisjointReplies.lean). The declarations are in `Barycenter.Fresh`.

## 中文

固定非负整数 \(a,v,B,C,D\)。`parallel` 证明，充分大 \(t\) 时，在半行 \(i\in[4t,5t)\) 中排除至多 \(t/\log^a t\) 个。每个保留半行、每个满足 `Shadow.allowed M B t` 的掩码和每个目标位串 \(E\) 都可选一个共同模板，保证所有符合模板的串满足 `Alignment.accurate`。选好模板后可任取有限指标族 \(I\)。每个指标自行指定

- 初始半行 \(i_j\)，距 \(i\) 至多 \(\log^C t\)，以及保留起始标签 \(p_j\in\mathrm{Shadow.labels}(t,i_j)\)。
- 由任一合模板位串经 `Shadow.changes t C D` 允许的至多 \(D\) 次块修改得到的二进制串。
- 任意逐步模式串，两种模式可自由交替。

令 \(F\) 为任意禁用值集，\(U=F\cup\{p_j:j\in I\}\)。若
\[
  512\cdot10^{12}\log^4(t)|I|\le t,\qquad
  32\cdot10^{12}\log^4(t)(|U|+1)\le t,
\]
则所有路径可一起永久实现。`never_repeat` 保证每一步的四个输出 \(q,r,m-q,m-r\) 内部互异且避开 \(U\)，不同时间或不同指标的输出集合互不相交。\(q\) 是下一步沿用的标签。起始标签之间允许重复。位串模板的准确度保证针对块修改之前的串。

在第 \(k\) 步，尺度 \(S=2^k t\)，当前半行 \(j\)，父标签 \(p\)，位 \(e\)，子行 \(m=2(2j+e)\)。`outcome` 中 \(q,m-q,r\) 为真素数，\(q\) 保持中央且可延续。模式为假时，\(m-r>1\) 满足 `Chen.Strict2`，含重数的素因子数至多二，且 \(|q+r-(4p+2e)|\le2\)。模式为真时四者均为真素数，误差至多 \(S/\log^v S\)。后一结论利用指数 \(v+1\) 的主线路径，在合法 \(j'\) 与相差三的另一合法位移中，选取使目标和与 \(m\) 模 12 不同的一项，再用模数参数二。这里未证明四真模式误差始终至多六。

`simultaneous` 还允许层间复制和分支。一般 `Plan` 要求各子节点有前驱，子半行等于前驱半行二倍加当前位，各边满足 `supports`，且从第 \(k\) 层发出的边数至多 \(S/(512\cdot10^{12}\log^4 S)\)。`supports_of` 从 `Routes.twoModes (v+1)` 提取局部条件。证明使用每层同时分配，把以前的全部输出加入禁用集，`more_space` 保证尺度加倍后仍有足够余量。

## English

Fix nonnegative integers \(a,v,B,C,D\). For all sufficiently large \(t\), `parallel` discards at most \(t/\log^a t\) half-rows \(i\in[4t,5t)\). For each survivor, admissible mask \(M\) of exponent \(B\) and target \(E\), one template gives `Alignment.accurate` for every following string before edits. Next choose an arbitrary finite family of routes. Each may start from any half-row within \(\log^C t\) of \(i\), with any retained initial label, any following bit string edited by `Shadow.changes t C D`, and any mode string. Let \(U\) be the union of the forbidden set and all starting labels. Under the two displayed size bounds all routes are simultaneously feasible forever.

At every transition the four outputs \(q,r,m-q,m-r\) are distinct, avoid \(U\) and never overlap outputs of a different transition, even across layers. This is `never_repeat`. Initial labels may coincide. The chosen \(q\) is retained for the next step. At scale \(S=2^k t\) with parent label \(p\), half-row \(j\), bit \(e\) and child row \(m=2(2j+e)\), the false mode gives three primes and a strict \(P_2\) with error \(|q+r-(4p+2e)|\le2\). The true mode gives four primes with error at most \(S/\log^v S\). To avoid \(q+r=m\) in the latter mode, the construction uses exponent \(v+1\), switches between legal shifts three indices apart and applies the route estimate with modulus parameter two. A uniform error of six in the four-prime mode remains open.

For a branching forest, `simultaneous` allows up to \(S/(512\cdot10^{12}\log^4 S)\) outgoing edges at each layer. Each edge must satisfy the predecessor and row recurrences and `supports`, supplied by `supports_of` on existing two-mode routes. The proof allocates a whole layer at once and adds all its outputs to the forbidden set. The lemma `more_space` propagates the remaining capacity after doubling the scale.
