# 双分支同一父标签 / Simultaneous branches at the same prime parent

## 结论

`DenseResult.lean` 中的 `Barycenter.ShiftMatrix.Dense.simultaneous_rows` 假设 `Barycenter.Transfer.IntervalEstimate`。该短区间估计是显式分析输入。其量词、整数立方和及修正项见 [MASK-TRANSFER.md](MASK-TRANSFER.md)。本文验证了从该假设到以下结论的蕴含关系。

任取自然数 $A,b$。对所有充分大的整数 $t$，除至多 $t/(\log t)^A$ 个行号外，以下结论对每个满足 $35t\le 4n\le36t$ 的偶数 $n$ 成立。定义
$$
 P_t(n)=\{p:n/2<p\le6t,\ p\text{ 和 }n-p\text{ 均为素数}\}.
$$
它等于 `Diagonal.heads (6*t) n`，且 $|P_t(n)|\ge t/(16\log^2 t)$。存在 $T_n\subseteq P_t(n)$ 满足 $|T_n|(\log t)^b\le |P_t(n)|$。对每个 $p\in P_t(n)\setminus T_n$，存在一个偏移 $d\in\{-2,0,2\}$，使得**同一标签和同一偏移同时覆盖两个分支**。具体地说，对 $e=0,1$ 分别取 $m=2n+2e$、$y=4p+2e+d$，则 $m<y$，并且至少
$$
 \frac{W(m)t}{8\cdot10^9\log^4t}
$$
个不同的 $q$ 满足 $r=y-q$ 且 $q,m-q,r,m-r$ 是两两互异的真素数，都在 $[m/4,3m/4]$ 内。这里 $W(m)\ge1$，详见 [MASK.md](MASK.md)。`Child` 对 $p$ 与 $n-p$ 同时成立，奇偶差额 $T-S$ 至少为上式的两倍。允许不同标签使用不同偏移，允许两个分支使用不同的子素数。仍有行例外和标签例外，不能据此推出原题的全称命题。

## 为什么能同时处理两个分支

原来的位移矩阵只筛选满足 $Q(n-p)$ 的父标签。这里允许任意谓词 $U(n,p)$，唯一需要的是其值与位移变量 $h$ 无关。平方后先补全 $h$，再展开两个列变量。固定四个父指标时，$U$ 只贡献与 $h$ 无关的零或一系数。因此 [MASK-TRANSFER.md](MASK-TRANSFER.md) 中的四点相关估计仍然成立。`Dense.dense_rectangles` 支持在看过候选数后选取失败点作为掩码。

对固定 $e,j$，失败点满足模 3 选出的 $j$ 与给定值相同，且其有效子素数数目低于加权门槛。若失败集合在矩形估计的密度范围内，把它整个代入估计就会与逐点不足相矛盾。取所有 $e,j$ 的并，得到 `discarded_bound` 的平面例外界 $t^2/(\log t)^K$，其中 $K$ 可任取。再按行计数，用二元哥德巴赫平均估计排除供给过低的行，得到上述两个独立对数幂的结果。十式二阶矩不参与该论证。

## English

Assuming `Transfer.IntervalEstimate`, for every fixed pair of exponents $A,b$ all sufficiently large $t$ have at most $t/(\log t)^A$ exceptional rows. In every other even row $35t\le4n\le36t$, put $P_t(n)=\{p:n/2<p\le 6t,\ p,n-p\text{ prime}\}$. There are at least $t/(16\log^2t)$ such labels. All but $|P_t(n)|/(\log t)^b$ of them admit **one displacement shared by both branches**. Each branch has the stated quantitative supply of ordered, pairwise distinct central prime quadruples. The displacement may depend on the label. The selected range is a proper subrange of all central labels. This theorem still leaves the external interval estimate and exceptional instances open.

The key extension allows an arbitrary two-variable mask. Completion in the shift remains valid for any such mask independent of that shift. Choosing the mask to consist exactly of failed points turns a lower bound on average into an upper bound on their number. No independence assumption on the two branches is needed.


## 全行比例 / Relative size

[DenseFraction](source/DenseFraction.lean) also uses the singular-series comparison with the whole central label set. Under the same interval input its theorem fraction_rows retains at least $1/448$ of all central prime parents on each remaining row, with one displacement per parent working in both branches. See the [proof log](verified/DenseFraction.log), [build instructions](README.md#reproduction) and [dependency order](order.json).
