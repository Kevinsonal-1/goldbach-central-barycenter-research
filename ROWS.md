# 双点重心问题的逐行、逐素数列与共同搭档定理

这是 L-goldbach-gn11-central-barycenter 的阶段成果。合并文件 [P2Rows.lean](source/P2Rows.lean) 仅导入 [AbundantTwo.lean](source/AbundantTwo.lean)。以下结果在该依赖链提供的定理上无额外猜想前提。精确声明在命名空间 `Barycenter.P2Rows`。

## 记号和每条边的结论

取充分大的自然数 t，令 L 为 t 的自然对数，W 为开区间 (4t,5t) 内的全部素数。对偶数 n ∈ [8t,10t)，P(n) 是所有满足 p 和 n−p 均为素数且 n ≤ 4p ≤ 3n 的父标签。不同次序分别计数。这里 n 自动大于等于 262144。

称 (n,p) 满足 `sound`，要求 p ∈ P(n)，p ≠ n−p，并对 p 与 n−p 两个方向分别满足以下性质。以其中之一 x 表示该方向。每个 e ∈ {0,1} 令 m = 2n+2e。任取 j ∈ {0,…,6}，令 y = 4x+2e+2j−6。若 3 整除 m 或 m 与 y 模 3 同余，则有严格多于 t/(2·10¹² L⁴) 个不同的 q，使得存在 r 满足以下全部条件。

* q，m−q，r 为素数，r < m，q ≠ r，m ≤ 4q ≤ 3m，q+r = y。
* m−r > 1，按重数计算至多有两个素因子。任意素因子 ℓ 都满足 t < ℓ¹²。

每个 e 至少有一个 y 达到这个数量且 |y−4x−2e| ≤ 2 以及 m ≡ y (mod 3)。这些是 [AbundantTwo.tickets](source/AbundantTwo.lean) 的基数结论。不同格、不同方向允许用不同的见证，没有额外宣称它们互不相交。

## 三个可直接调用的定理

**`dense_core A B`。** 任取自然数 A、B，充分大 t 时有行例外集 R 和素数列例外集 C，分别不超过 t/Lᴮ 和 |W|/Lᴮ。R 即 `blockedRows excluded (A+3) t`，C 即 `blockedCols excluded (A+3) t`。定义 R、C 时允许收录目标区间以外的数，这里给出的是两者的总基数上界。

* 对每个保留的偶数 n，`rowGood (A+3) t n` 是 P(n) 中的子集。损失不超过 |P(n)|/Lᴬ，留下至少 t/(32L²) 个标签。留下一个 p 就同时留下其互补标签 n−p，均满足 `sound`。
* 对每个 p ∈ W \\ C，`mates (A+3) t p` 是 W 中的子集。损失不超过 |W|/Lᴬ，留下至少 t/(32L) 个搭档 s。搭档关系对称，s 也在保留列中，p ≠ s，p+s 是保留行，其中 p、s 都是保留标签，且满足 `sound`。

**`robust a b`。** 任取自然数 a、b，充分大 t 时，令 k₀ = a+1+b+3，使用对应的保留素数集 `primeGood k₀ t`。它的补集有任意固定的对数幂节省，见 `budget_cols` 与 `sparse_excluded`。任取至多 Lᵇ 个保留素数构成 Q。全部 W 中，至少 |W|(1−L⁻ᵃ) 个、同时至少 t/(32L) 个保留素数 s 能与每个 p ∈ Q 配对。所有配对均满足上述双向结论。进一步，任意子集 T ⊆ W 只要 |T|Lᵃ > |W|，便对每个整数 0 ≤ k ≤ Lᵇ 含有 k 个两两匹配的保留素数。

**`packing a b`。** 取相同参数，任意整数 1 ≤ k ≤ Lᵇ，任意 T ⊆ W，可取互不重叠的一族 k 元团，每团内任意不同的 p、s 满足 `sound t (p+s) p`。所有团覆盖 T 至仅剩至多 |W|/Lᵃ 个未覆盖素数。分母是整个 W 的基数。对远小于 |W|/Lᵃ 的 T，这一覆盖上界可以没有实质内容。不同团之间没有额外的配对要求。

## 证明与来源

1. [rowHead](source/P2Rows.lean#L6) 直接利用 [TwoPrimes](source/TwoPrimes.lean) 中 `Twin.locating` 和 `Twin.exceptions` 的已核验区间估计。对非例外行 n 找到 N 满足 4N ≤ 3n、2n ≤ 3N，于是 `Diagonal.heads N n` 中的每个标签都在中央。得到 |P(n)| ≥ t/(16L²)。素数列的下界 |W| ≥ t/(16L) 使用 `Diagonal.slice_lower` 和 [ThreePrimes](source/ThreePrimes.lean) 中 `Triple.actual_lower` 的变标方法。上述证明链依赖 [Window](source/Window.lean) 对 lixiang90/AnalyticNumberTheory-Lean 的改编，原许可为 Apache 2.0。
2. [rowThin](source/P2Rows.lean#L96) 从任意稀少二维集 F 出发，先加上其补标签像，再沿第一、第二坐标投影。以每条纤维 t/Lᵃ 作为超载阈值。双计数表明超载行、列各自都有任意固定的对数幂节省。这里沿用 同题已有的 Slices 引理 的纤维计数思路，允许自选投影和对数指数。
3. [rowCover](source/P2Rows.lean#L201) 与 [rowMass](source/P2Rows.lean#L303) 同时扣除坏边、例外行列与对角。对非例外端点，丢弃数最多为三个稀少集合的基数和再加一。提高超载指数 3 后，仍分别保有第一步所给下界的一半，且相对损失具有任意固定的对数幂节省。
4. [rowCommon](source/P2Rows.lean#L382) 对任意 Q 使用不相容搭档集合的并集上界。超载指数取 a+1+b+3 就足够同时照顾 |Q| ≤ Lᵇ 的所有 Q。
5. [rowLinks](source/P2Rows.lean#L481) 以 `AbundantTwo.excluded` 实例化通用计数，接入每格的 3+P₂ 多解定理。[rowClique](source/P2Rows.lean#L573) 从共同搭档中递推加入新点。[rowPack](source/P2Rows.lean#L659) 对 T 的基数做强归纳，每一步删去选出的一个完整团，直到剩余量小于等于阈值。

参见[统一复现说明](README.md)和[独立核验日志](verified/P2Rows.log)。
