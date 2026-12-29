# 正比例行上的双素父标签 / Two prime parents on a positive fraction of rows

## 结论

入口 `DualRows.lean`，定理 `Barycenter.DoubleRows.positive_rows`。存在绝对正数 c₀、c₁、rate 和 rowBill。对每个充分大的 X，区间 [2X,4X] 内有至少 X/rowBill 个不同的偶数 n，每个 n 都≥262144。设

    A(n) = {p : n≤4p≤3n，p 和 n−p 都是素数}。

对每一个上述 n，存在同一个集合 D⊆A(n)，满足

    #D ≥ X/(8 c₁ log² X)，    #D ≥ (rate/8)·#A(n)。

每个 p∈D 都有 p≠n−p。对于同一个 p 和两个分支 e=0,1，写 m=2n+2e，y=4p+2e。每个分支至少有 c₀X/(2 log⁴ X) 个不同的 q，满足 n 的子行上的中心约束 m≤4q≤3m，且存在 r 使 q+r=y，q、m−q、r、m−r 是两两不同的素数。这里的精确和式无需误差。两个分支可以使用不同的 q。只要求 q 在中心区，不额外要求 r 在中心区。

这条结论没有附加 Fourier 假设。它保证一个固定正比例的行，再在每个选中行中保证一个固定正比例的真实双素标签。尚未得到除稀疏例外外的全部行，也没有对每个指定标签给出结论。常数是理论估计，未计算可用门槛。

## Proof and scope

For every sufficiently large X, at least X/rowBill distinct even n in [2X,4X] have a set D containing at least X/(8 c₁ log² X) labels and at least a rate/8 fraction of all central prime-pair labels in the row. For each p in that same D the primes p and n−p differ. For **both** e=0 and e=1 there are at least c₀X/(2 log⁴ X) choices of q with m=2n+2e, m≤4q≤3m, q+r=4p+2e and four pairwise distinct primes q,m−q,r,m−r. No extra centrality of r is claimed. This gives a positive proportion of rows and does not address every individual row.

The total mass comes from the existing `Overlap.winners_lower` and `Overlap.winners_frequent`. The row square bound is `Quartet.row_square` from FourRows. The active-row estimate in FullRows adapts the existing FourDensity argument, with attribution preserved in the source. DualMoment applies Cauchy's inequality to the active rows. It yields rowBill=64·Quartet.major·c₁². On a winning label, q=r is already excluded and q+r=m is impossible. The only remaining repeated coordinates require q=m/2 or r=m/2. DualWitness deletes at most those two points and retains half of the established lower bound.

## 复编 / Reproduction

[FullRows](source/FullRows.lean), [FourCells](source/FourCells.lean), [FourForms](source/FourForms.lean) and [FourTest](source/FourTest.lean) import [JointOverlap](source/JointOverlap.lean) in this build. It consolidates the underlying overlap lemmas. Use the [build order and hashes](order.json) and [replay commands](README.md#reproduction).
