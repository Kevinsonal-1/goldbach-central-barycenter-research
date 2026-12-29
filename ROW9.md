# 加入一个素数父标签 / One prime parent label

## 逐行结论

入口 `NineResult.lean`，命名空间 `Barycenter.RowEight.Nine`。对任意固定自然数 A，充分大的每个自然数 t，都有一个至多 t/log^A t 行的例外集 `failures t`。对所有 8t≤n<10t 的非例外偶数 n，分别对 e=0,1，令 m=2n+2e。至少有

    t / (factor · ρ(m)^4 · log t)

个不同的素数 p，满足 n≤4p≤3n、2p<n、gcd(n−p,6)=1。其中 ρ(m)=exp(∑_{ℓ|m, ℓ 为素数}1/ℓ)，factor 为固定正实常数。若 3∤n，取 y=4p+2e。若 3|n，取 y=4p+2e+2。每个 p 至少有 t/(8·10⁹ log⁴ t) 个不同 q 使 r=y−q，且 q,r 都在 [m/4,3m/4] 内，q、m−q、r、m−r 是两两不同的素数。同一票集的 T−S 至少为 t/(4·10⁹ log⁴ t)。

更一般的 `prime_classes` 允许任意 0≤j≤6 和 r₀∈{1,2}，令 y=4p+2e+2j−6、p≡r₀ mod 3。只要求 m≡0 mod 3 或 m≡4r₀+2e+2j mod 3，适用同一个例外集。此一般版本不自动保证补项与 6 互素。两分支的 p 集可以不同，未证明 n−p 必为素数，也未覆盖指定的每一个父标签。

## 方法

使用已有 `RowsPrime.sparse_bound` 与 `Rect.rectangles4`。固定父素数区间 (3t+2,3t+2+⌊t/2⌋] 和模 3 的一类，先用已有 Siegel–Walfisz 输入给出其素数个数的线性对数下界，再将矩形平均下界转为逐行总质量下界。新增的第九个局部条件排除 y≡2e+2j−6 (mod ℓ)。它与八式中原有的四个方向两两独立。因而对任意固定整数平移 a 以及任意只含 4p+a 的集合 Y，其中 p>t 为素数，均有

    ∑_{y∈Y} Cₘ(y)² · log⁹ t ≤ major · ρ(m)^4 · t³ .

这里 Cₘ(y) 为两个有序中心双素首项之和恰为 y 的计数。将它同逐行总质量下界相结合，再去除重合项，得到以上 `prime_rows`。这个估计依赖 `RowEight` 中的若干基础模块。它不声称每个 p 或每行都通过。

## Quantifiers in English

For each fixed nonnegative integer A and every sufficiently large t, at most t/log^A t rows are exceptional. For every remaining even n in [8t,10t) and each e in {0,1} separately, there are at least t/(factor·ρ(m)^4·log t) distinct primes p with m=2n+2e, n≤4p≤3n, 2p<n and gcd(n−p,6)=1. The sum y is 4p+2e when 3 does not divide n and 4p+2e+2 otherwise. For each p there are at least t/(8·10⁹ log⁴ t) different q with r=y−q, q and r both central, and q,m−q,r,m−r pairwise distinct primes. The corresponding Liouville deficit is at least t/(4·10⁹ log⁴ t). The label sets for the two values of e may differ. The primality of n−p and success for a prescribed label remain open here.

The more general statement `prime_classes` uses the same exception set for every admissible residue r₀ in {1,2}, e in {0,1} and shift j in [0,6]. It imposes p≡r₀ (mod 3) and uses y=4p+2e+2j−6, subject to the displayed local condition. The complementary label need not be coprime to 6 in that formulation.

## Verification

See [the complete build instructions](README.md#reproduction) and the [dependency subset](ROW9-LIST.tsv). The finite-box calculation adapts MeetShift, MeetPeriod and FourTest. The progression and rectangle inputs come from PrimeParents, PrimeRows and RectPrime.
