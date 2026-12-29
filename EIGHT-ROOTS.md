# 八个精确起始标签共用一片无重叠森林 / Eight exact starts in one disjoint forest

[EightRoots.lean](source/EightRoots.lean) imports [ChoiceTree.lean](source/ChoiceTree.lean). The main theorems are in `Barycenter.Fresh`. See [the tree construction](CHOICE-TREE.md) and [the two transition modes](FRESH-ROUTES.md).

## 中文

### 如何选行与八个起始标签

固定非负整数 \(a,b,v,B\)。令 \(L=\log t\)，\(\mathcal P_t\) 为 \((16t,17t]\) 内的素数。`all_windows_eight` 给出以下结论。

1. 对充分大 \(t\)，先选 \(Q\subseteq\mathcal P_t\)，满足 \(|\mathcal P_t\setminus Q|L^a\le|\mathcal P_t|\)。
2. 任取 \(p\in Q\)、整数 \(1\le d\le L^b\) 和包含 \(p\) 的闭区间 \([u,u+h]\)，其中 \(u,h\) 为自然数且 \(hL^b\ge t\)。可选至少 \(t/(2^{27}L^{a+3b+16})\) 个不同的 \(s\in\mathcal P_t\cap[u,u+h]\)，均有 \(s\equiv p\bmod d\)，且 \(0<|s-p|<t/L^{b+1}\)。
3. 对每个这样的 \(s\) 单独固定 \(n=p+s\)。这是偶数，\(p,s\) 都是实际中央父标签。由 `eight_of_nearby`、`exact_start`，可同时选两个不同的正距离 \(x_0,x_1\)。对 \(e=0,1\)，子行为 \(m_e=2(n+e)\)，其四个起始标签为
\[
2p+e+x_e,\quad 2p+e-x_e,\quad 2s+e-x_e,\quad 2s+e+x_e .
\]
前两数之和恰为 \(4p+2e\)，后两数是各自关于 \(m_e\) 的互补数。`launch_card`、`launch_ok` 证明八个数全为不同真素数，均避开 \(p,s\)，各自属于 `Shadow.labels (8*t) (n+e)`。

### 一次选定共用森林

由 `eight`，在两个距离固定之后，令 \(T=8t,\ S_k=2^k T,\ L_k=\log S_k\)。任取行位掩码 \(M\)，要求每个前缀 \(k\) 均有 \(2^{|\{j<k:M_j=1\}|}\le L_k^B\)。任给目标行位串 \(E\)，存在共同模板 \(\alpha\)。凡二进制行串 \(\sigma\) 在 \(M=0\) 处遵守 \(\alpha\)，均满足 `Alignment.accurate M E σ`。即在每个前缀中，若 \(g\) 个位置满足 \(M=0\)，其中 \(r\) 个与目标相同，则 \(g+\sqrt g<2r+1\)。

接着任给模式模板 \(\beta\)，可选**同一片森林** \(R\) 同时支持八个根，以及每个根上所有上述 \(\sigma\) 与所有合法模式串 \(\tau\)。模式自由掩码为 \(N=\mathrm{free}(B+1,T)\)，只在 \(N=0\) 处要求 \(\tau=\beta\)。前 \(k\) 个模式位中，固定位置至多 \((B+5)\log_2 L_k\) 个。各根可以独立选择路径。

`read_grove` 以根 \((e,\ell)\) 为输入，从半行 \(i_0=n+e\) 和标签 \(p_0=\ell\) 出发。递推 \(i_{k+1}=2i_k+\sigma_k\)，当前子行为 \(m=2i_{k+1}\)。四个新值 \(q,r,m-q,m-r\) 全部互异并避开原父对及八个根。标签 \(q=p_{k+1}\) 继续保留。记 \(\Delta=|q+r-(4p_k+2\sigma_k)|\)。

- 若 \(\tau_k=0\)，前三项为真素数，第四项满足 `Chen.Strict2`，\(\Delta\le2\)。
- 若 \(\tau_k=1\)，四项全为真素数，\(\Delta L_k^v\le S_k\)。

`separate` 证明两个输出集合只要层数不同、根不同，或同层同根下两条路径在这一层或更早的行位或模式位上发生过分叉，就互不相交。相同前缀使用同一条边。

初始精确性只涉及从 \(n=p+s\) 到两个子行的首步。森林可依赖 \(p,s,M,E,\beta\)。不同搭档 \(s\) 所对应的森林之间没有全局互斥承诺。仍未覆盖任意指定偶数行、所有父标签或所有预设行串，后续四真模式仍允许随尺度增长的误差。

## English

### Starts and quantifiers

Fix nonnegative integers \(a,b,v,B\). Write \(L=\log t\), and let \(\mathcal P_t\) be the primes in \((16t,17t]\). For all sufficiently large \(t\), `all_windows_eight` first retains \(Q\subseteq\mathcal P_t\), with \(|\mathcal P_t\setminus Q|L^a\le|\mathcal P_t|\). Then choose any \(p\in Q\), integer \(1\le d\le L^b\) and closed interval \([u,u+h]\) containing \(p\), with nonnegative integer endpoints and \(hL^b\ge t\). There are at least \(t/(2^{27}L^{a+3b+16})\) distinct partners \(s\in\mathcal P_t\cap[u,u+h]\) satisfying \(s\equiv p\bmod d\) and \(0<|s-p|<t/L^{b+1}\).

For each such partner separately take \(n=p+s\). Both \(p,s\) are genuine central labels. The theorems `eight_of_nearby` and `exact_start` give two distinct positive distances \(x_0,x_1\). On each child row \(m_e=2(n+e)\), the four displayed quantities above have an exact first-pair sum \(4p+2e\). By `launch_card` and `launch_ok`, all eight are distinct primes, avoid \(p,s\), and belong to the respective retained sets.

### One forest for all eight starts

After the distances are fixed, put \(T=8t,\ S_k=2^k T,\ L_k=\log S_k\). Choose any row mask \(M\) with \(2^{|\{j<k:M_j=1\}|}\le L_k^B\) for every \(k\), and any target \(E\). There is a shared row template \(\alpha\) giving `Alignment.accurate` for every row string \(\sigma\) following it outside \(M\). Next choose any mode template \(\beta\). The same forest \(R\) works for all eight roots and every admissible pair of strings. Mode strings \(\tau\) must agree with \(\beta\) outside \(N=\mathrm{free}(B+1,T)\), fixing at most \((B+5)\log_2 L_k\) mode positions in each prefix of length \(k\).

The theorem `read_grove` starts at half-row \(i_0=n+e\) and label \(p_0=\ell\) for root \((e,\ell)\). Write \(i_{k+1}=2i_k+\sigma_k\), \(m=2i_{k+1}\) and \(\Delta=|q+r-(4p_k+2\sigma_k)|\). Each new quartet \(q,r,m-q,m-r\) has four distinct values, avoiding the original parent pair and all eight starts. The next retained label is \(p_{k+1}=q\). Mode zero gives three primes, `Chen.Strict2` for the fourth entry and \(\Delta\le2\). Mode one gives four primes with \(\Delta L_k^v\le S_k\). The theorem `separate` proves disjointness for different depths, different roots or any divergence in the two prefixes up through the current step.

Exactness concerns the first transition from \(p+s\). Forests may depend on \(p,s,M,E,\beta\). No disjointness between forests for different partners is asserted. Arbitrary prescribed even rows, parent labels and row strings remain outside this guarantee. The four-prime error after launch may grow with scale.
