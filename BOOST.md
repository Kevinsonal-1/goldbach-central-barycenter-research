# 保留行因子的矩形下界 / Weighted rectangle bound and prime parents

## 主要结论

`BoostResult.lean` 引入的 `Barycenter.RowEight.Boost.prime_rows` 加强了 `Nine.prime_rows` 的计数。对每个自然数 A，充分大的每个自然数 t，存在至多 t/log^A t 行的例外集 `Boost.failures t`。对区间 [8t,10t) 内的每个非例外偶数 n，分别对 e=0,1，有至少 t/(C log t) 个不同的真素数 p，满足

- n≤4p≤3n，2p<n，gcd(n−p,6)=1。
- 记 m=2n+2e。若 3∤n，取 y=4p+2e。若 3|n，取 y=4p+2e+2。
- 至少有 W(m)t/(8·10⁹ log⁴ t) 个不同的 q，令 r=y−q 后，q,m−q,r,m−r 为两两不同的素数，q 和 r 都是中心标签。
- 对 `AbundantTwo.tickets` 上原有的 Liouville 计数，T−S 至少为 W(m)t/(4·10⁹ log⁴ t)。

常数 C=`Boost.cost` 严格为正且不依赖 m、A、n、t。记 ρ(m)=exp(∑_{ℓ|m, ℓ素}1/ℓ)，W(m)=max(1,ρ(m)²/H)，H=exp(2(4+∑_{ℓ≤17, ℓ素}1/ℓ))。p 的数量下界中已完全消去 ρ(m)⁴。仍未证明 n−p 本身为素数。两个 e 的标签集合可能不同。充分大阈值没有数值化。

`Boost.prime_classes` 支持任意 e∈{0,1}、j∈[0,6] 及 r₀∈{1,2}，其中 p≡r₀ mod 3，y=4p+2e+2j−6。局部条件是 m≡0 mod 3 或 m≡4r₀+2e+2j mod 3，同一例外集适用于所有这些选择。一般版本没有补项与 6 互素的保证。

## 可复用接口

以下声明均在 `Barycenter.RowEight.Boost` 内。对只需矩形估计的使用者，导入 `BoostRect` 即可。

| 声明 | 量词与用途 |
| --- | --- |
| `density_gain` | 每个 Clean 单元、每个 z≥16、每个附加素数集，局部密度下界为 boost(z,m)/(5400 log⁴ z)。 |
| `row_compare` | m>0，z≥16，log m≤2z 时，ρ(m)²≤H·boost(z,m)。 |
| `power_one` 与 `power_floor` | 每个 m 都有 W(m)≥1 和 ρ(m)²≤H·W(m)。 |
| `rect_power a` | 固定任意自然数 a，充分大 t，每个 t≤u≤12t、每个满足 Board t u 的笛卡尔积 M×Y，若 t²≤#(M×Y)logᵃ t，则 t∑_{m∈M,y∈Y}W(m)≤2·10⁹ log⁴ t·Rect.total(t,u,M,Y)。不需要 M 或 Y 为区间。 |
| `shortage_bound a` | 在上述 u 范围，对每个固定 Y，满足逐点 Board 且总命中量未达到 W(m)·#Y·t/(2·10⁹ log⁴ t) 的 m 行数乘以 #Y·logᵃ t 严格小于 t²。 |
| `power_rule` 与 `cancel_power` | 从加权总质量、九式能量和 #Y≥t/(16 log t)，得到至少 t/(C log t) 个高命中位置。 |
| `prime_classes` 与 `prime_rows` | 在素数父标签区间中实例化，按前述量词给出逐行结论。 |

证明在 ℓ|m 时使用四个局部排除余数实际至多两个，恢复因子 exp(2/ℓ)。高低截断沿用 Rect 和 LocalFourth 的短筛，同时保留 z≥log t。由 #primeFactors(m)≤2 log m，尾和损失至多 4。因而矩形下界恢复 W(m)，柯西不等式平方后的 W(m)² 吸收九式能量中的 ρ(m)⁴。

## English summary

For every fixed natural A and all sufficiently large t, discard at most t/log^A t rows. For every remaining even n in [8t,10t) and each e in {0,1} separately, at least t/(C log t) distinct primes p are central, satisfy 2p<n and gcd(n−p,6)=1, and admit at least W(m)t/(8·10⁹ log⁴ t) distinct four-prime solutions. Here m=2n+2e and W(m)=max(1,ρ(m)²/H) as above. The sum is 4p+2e when 3∤n, and 4p+2e+2 otherwise. All four primes are pairwise distinct and both child labels are central. The Liouville deficit is at least W(m)t/(4·10⁹ log⁴ t). C is absolute. This does not require n−p to be prime or a common p for both e.

The reusable theorem `Boost.rect_power` retains the same hypotheses, threshold and right-hand constant as the existing rectangle estimate and replaces the left-hand cardinality by a sum of W(m). For every prime ℓ dividing m, at most two local residues are excluded. This yields an exp(2/ℓ) gain for ℓ>16. Keeping z≥log t bounds the omitted reciprocal-mass tail. The square of the resulting row weight absorbs the fourth power of ρ(m) in the ninth-form energy estimate.

## Reproduction

See [the complete build instructions](README.md#reproduction) and [the dependency subset](BOOST-LIST.tsv). The proof adapts TripleLower, LocalFourth, RectPrime, PrimeRows and PrimeParents. The preceding local sieve calculations are in [ROW8](ROW8.md) and [ROW9](ROW9.md).

`python -B nine_sample.py` requires `row_sample.py` in the same directory. The exact checks at t=32,64,128,256 concern geometry, residue classes and finite witness counts only. They do not certify eventual thresholds. Results are recorded in `nine_sample.csv` and `nine_sample.log`.
