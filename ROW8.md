# 固定行四素数位置的数量 / Four-prime counts on individual rows

## 已核验的范围

入口是 `RowEight.lean` 的 `Barycenter.RowEight.central_rows`。对每个固定自然数 A 和每个固定整数 K ≥ 1，当 X 充分大时，存在一个例外集 `miss X`，其大小至多为 X / log^A X。对 [X,2X] 内每个不在此集合的偶数 n，分别取 e=0,1，均有至少 n / bill(K) 个整数 p 满足

- n ≤ 4p ≤ 3n，p ≡ n/2 (mod K)，p ≠ n/2。
- 写 m=2n+2e 和 y=4p+2e。至少有 ρ(m)²m / (49152 log⁴ m) 个不同 q 可取 r=y−q，使 q、m−q、r、m−r 为两两不同的素数，且 q 和 r 都在 [m/4,3m/4] 内。其中 ρ(m)=exp(∑_{ℓ∣m, ℓ 素}1/ℓ)。
- 对所有满足 4t<m 的自然数 t，前述解均落入 `Parity.trueSet`。以同一组 `AbundantTwo.tickets` 为底集，T−S ≥ ρ(m)²m / (24576 log⁴ m)。

常数 bill(K)=toll·(4K)² 为正，toll 见 `RowRich.lean`。例外集 `miss X` 独立于 A、K 和 e。更强的 `varying_modulus` 同时适用于全部满足 4K≤m 的 K，给出 m≤bill(K)(#tags+1)。两个 e 所对应的 p 集合可以不同。p、n−p 没有素性保证，不能据此推出原题中每一个给定的父标签都通过。充分大门槛没有数值化。

## 证明概要

固定 m，令 Aₘ 是所有中心双素拆分的首项，Cₘ(y) 是其中满足 y−q∈Aₘ 的 q 数量。

1. 三维变量 (y,q,q′) 的四个线性式 q、y−q、q′、y−q′ 各排除模 ℓ 的 0 与 m 两个余数。若 ℓ∣m，两者重合。因此每个式子的局部宽度为 1 或 2。四个斜率两两线性无关。平移求和给出局部中心化指标的精确协方差，截断的平方筛给出 ∑ᵧ Cₘ(y)² log⁸ m ≤ sieveLoss·ρ(m)⁴m³，适用于所有充分大的 m。
2. 正偶数 m 的二元哥德巴赫奇异级数 ≥ ρ(m)/2。利用二元加权平均误差和素数幂的误差界，在除去上述少数行后得到 |Aₘ| ≥ ρ(m)m / (64 log² m)。两步中的 ρ(m)⁴ 相消。
3. 按 q 模 d 分组。同一类的 q、a 给出 y=m+q−a 和 r=m−a，故 ∑_{y≡m mod d} Cₘ(y) ≥ |Aₘ|²/d。对 1≤d≤m 的每个 d，只保留 6m·Cₘ(y) ≥ |Aₘ|² 的位置仍有至少一半质量。再用柯西不等式得到数量下界。
4. 删除 y=m。每个剩余位置至多删去 q=y/2、m/2、y−m/2 三种候选就满足四项互异。取 d=4K 后对应的 p 为中心整数。精确 Liouville 恒等式给出缺口。

## Verified statement in English

Fix an integer A ≥ 0 and an integer K ≥ 1. For all sufficiently large X the common exception set `miss X` has at most X / log^A X elements. For each even n in [X,2X] outside it and for each e in {0,1} separately, there are at least n / bill(K) integers p with n ≤ 4p ≤ 3n, p ≡ n/2 (mod K), p ≠ n/2. Set m=2n+2e, y=4p+2e. For each such p at least ρ(m)²m / (49152 log⁴ m) distinct q admit r=y−q with four pairwise distinct primes q,m−q,r,m−r and both q,r central. Here ρ(m) is the exponential of the sum of reciprocal distinct prime divisors. The Liouville deficit T−S on the existing ticket set is at least twice this lower bound for each natural t with 4t<m. The sets of labels for e=0 and e=1 may differ. Neither p nor n−p is required to be prime. The result gives no universal statement for a prescribed label and no effective numerical threshold.

The stronger uniform form `varying_modulus` gives m≤bill(K)(#tags+1) for all 1≤4K≤m, with bill(K)=toll·(4K)². The energy bound holds on every sufficiently large row. The binary singular series lower bound absorbs the fourth power of the row factor. A residue-wise Cauchy inequality, followed by exclusion of the axis and at most three points in each fiber, completes the estimate.

## 复核与来源 / Verification and provenance

- `ROW8-LIST.tsv` lists the recursive source closure in dependency order, with SHA-256 checksums, flat module destinations and relative source paths. Preserve the ANT license and original source notices. Use Lean and Mathlib 4.36.0. Compile modules in order with `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`. Keep the directory holding compiled modules on LEAN_PATH.
- The box and finite sieve arguments adapt the existing MeetShift, MeetPeriod and FourTest proof blocks. The lower-bound transfer adapts Barycenter.Diagonal.mass_bound and Barycenter.Twin.exceptions in TwoPrimes. The analytic input is the existing Window extension and the Apache-2.0 AnalyticNumberTheory-Lean sources, including the binary Goldbach mean and `half_le_prod_one_sub_inv_sq`. See the bundled license. No priority claim is made.
- `python row_sample.py` enumerates all even n from 4096 through 4158 for both e, checking integer counting identities, the modulus bounds and the exclusion of repeated coordinates. The 64 rows contain 994005 ordered pairs and 528320 row/modulus cases. See `row_sample.csv` and `row_sample.log`. These finite checks do not test the eventual thresholds.

- The complete build and axiom checks are in [the project instructions](README.md#reproduction).
