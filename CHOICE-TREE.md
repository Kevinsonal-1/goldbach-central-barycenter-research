# 一棵可重复选择的无重叠路径树 / A single tree of disjoint transitions

[ChoiceTree.lean](source/ChoiceTree.lean) imports [FreshRoutes.lean](source/FreshRoutes.lean). All the main declarations below are in `Barycenter.Fresh`. See also [Shadow.lean](source/Shadow.lean) and [Alignment.lean](source/Alignment.lean).

## 中文

### 定理与选择顺序

记 \(S_k=2^k t\)，\(L_k=\log S_k\)，位序从零开始。对掩码 \(M\)，记 \(W_M(k)=2^{|\{j<k:M(j)=1\}|}\)。`Shadow.allowed M B t` 表示每个 \(k\) 均有 \(W_M(k)\le L_k^B\)。掩码值为一的位置可任意改写，其余位置必须等于给定模板。

`universal_tree` 的量词如下。

1. 固定非负整数 \(a,v,B\)。对充分大 \(t\)，模式自由掩码 \(N=\mathrm{free}(B,t)\) 只依赖 \(B,t\)。其补掩码 \(\mathrm{fixed}(B,t)\) 满足 \(W_{\mathrm{fixed}}(k)\le L_k^{B+4}\)。半行例外集为 `Routes.excluded (v+1) (B+3) 0 0 t`，基数至多 \(t/L_0^a\)。
2. 任取例外集外的半行 \(4t\le i<5t\)，原行为 \(n=2i\)。任取符合上界的行位掩码 \(M\) 和任意目标位串 \(E\)。存在一个二进制模板 \(\alpha\)，且起始保留标签集 `Shadow.labels t i` 非空。凡 \(\sigma\) 在 \(M=0\) 处与 \(\alpha\) 相同，都满足 `Alignment.accurate M E σ`。具体地，每个前缀内，若 \(g\) 是 \(M=0\) 的位置数，\(r\) 是这些位置中与 \(E\) 相符的个数，则 \(g+\sqrt g<2r+1\)。
3. 接着任取模式模板 \(\beta\) 和任一保留起始标签 \(p\)。存在一棵固定的树 \(R\)。同一个 \(R\) 同时适用于每一对二进制串 \((\sigma,\tau)\)，其中 \(\sigma\) 在 \(M=0\) 处遵守 \(\alpha\)，\(\tau\) 在 \(N=0\) 处遵守 \(\beta\)。整棵树在指定这两条串之前就已选好。改变 \(\beta\) 或 \(p\) 允许重新选树。

### 各步的结论

`read_tree` 给出沿任一路径的实际标签。令 \(i_0=i,\ p_0=p,\ i_{k+1}=2i_k+\sigma_k\)，子行为 \(m=2i_{k+1}\)。第 \(k\) 次转移产生
\[
q,\quad r,\quad m-q,\quad m-r,\qquad p_{k+1}=q.
\]
四个数互不相同，都避开 \(p\)。前三个是真素数，且 \(q\) 是下一层保留的中央标签。令 \(\Delta=|q+r-(4p_k+2\sigma_k)|\)。

- \(\tau_k=0\) 时，\(\Delta\le2\)，且 \(m-r\) 满足 `Chen.Strict2`，因而大于一且含重数的素因子数至多二。
- \(\tau_k=1\) 时，四个数全是真素数，且 \(\Delta L_k^v\le S_k\)。

`diverged` 证明两次输出在以下任一情形下互不相交。其一是层数不同，其二是层数同为 \(k\) 且两路径在某个 \(u\le k\) 的行位或模式位上出现过不同。相同前缀读取同一条边。子行号可以重合，分叉后的输出值不会重合。

### 可自由选择的位置与边界

`few_fixed` 表明前 \(k\) 个模式位中被固定的个数至多 \((B+4)\log_2 L_k\)。`open_prefix` 在充分大 \(t\) 时还给出初段保证。若 \(4096000000000000\,L_k^{B+4}\le t\)，则从零到 \(k\) 的所有模式位都自由。`prepared_tree` 的证明将行位前缀与模式前缀配对，并把每层的输出请求数控制在 [永久无重叠分配](FRESH-ROUTES.md) 允许的范围内。`branch_all` 还可预禁有限值集 \(F\)，条件为 `space t (F ∪ {p})` 及相应的局部路径输入。

行位掩码 \(M\) 仍受宽度限制。上述模式自由度没有扩大任意指定行位串的覆盖范围。例外半行没有消除，且四真模式的误差界仍可随尺度增长。这里没有证明原猜想，也没有断言同一棵树适用于所有 \(\beta,p\)。

## English

### Order of quantifiers

Write \(S_k=2^k t\), \(L_k=\log S_k\), and \(W_M(k)=2^{|\{j<k:M(j)=1\}|}\), with indices starting at zero. A mask permits arbitrary bits at its ones and requires agreement with its template elsewhere.

The theorem `universal_tree` has the following order of choices.

1. Fix nonnegative integers \(a,v,B\). For sufficiently large \(t\), the mode mask \(N=\mathrm{free}(B,t)\) depends only on \(B,t\). Its complement satisfies \(W_{\mathrm{fixed}}(k)\le L_k^{B+4}\) for all \(k\). The exceptional set `Routes.excluded (v+1) (B+3) 0 0 t` has size at most \(t/L_0^a\).
2. Choose any surviving half-row \(4t\le i<5t\), giving initial even row \(2i\). Then choose any row mask \(M\) with \(W_M(k)\le L_k^B\) for every \(k\) and any target \(E\). There is a binary template \(\alpha\), and the retained set `Shadow.labels t i` is nonempty. Every row string \(\sigma\) following \(\alpha\) outside \(M\) satisfies `Alignment.accurate`. In every prefix let \(g\) count positions outside \(M\) and \(r\) count matches with \(E\) at those positions. Then \(g+\sqrt g<2r+1\).
3. Now choose any binary mode template \(\beta\) and any retained starting label \(p\). There exists a single tree \(R\) for all pairs \((\sigma,\tau)\), where \(\sigma\) follows \(\alpha\) outside \(M\) and \(\tau\) follows \(\beta\) outside \(N\). The tree is chosen before either string. Changing \(\beta\) or \(p\) may change the tree.

### Outputs and scope

By `read_tree`, start at \(i_0=i,\ p_0=p\) and set \(i_{k+1}=2i_k+\sigma_k\), \(m=2i_{k+1}\). The four outputs \(q,r,m-q,m-r\) at step \(k\) are distinct and avoid \(p\). The first three are primes. The next label \(p_{k+1}=q\) remains central and retained. For \(\Delta=|q+r-(4p_k+2\sigma_k)|\), mode zero gives \(\Delta\le2\) and `Chen.Strict2` for \(m-r\), which is greater than one and has at most two prime factors counted with multiplicity. Mode one gives four primes with \(\Delta L_k^v\le S_k\).

By `diverged`, output sets are disjoint at different depths, and also at equal depth \(k\) if either string differed at any index \(u\le k\). A common prefix uses the same edge. Equal child row numbers are allowed.

By `few_fixed`, at most \((B+4)\log_2 L_k\) of the first \(k\) mode positions are fixed. For sufficiently large \(t\), `open_prefix` makes all mode bits from zero through \(k\) free whenever \(4096000000000000\,L_k^{B+4}\le t\). The lemma `prepared_tree` pairs row and mode prefixes within the capacity of [the disjoint allocation theorem](FRESH-ROUTES.md). With the appropriate local route hypotheses and `space t (F ∪ {p})`, `branch_all` additionally allows a finite forbidden set \(F\).

The width restriction on the row mask remains. Freedom to choose modes does not give every prescribed row string. Exceptional half-rows remain, the four-prime error may grow with scale, and the original conjecture remains open.
