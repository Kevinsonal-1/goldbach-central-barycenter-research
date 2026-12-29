# 互不相交的二次幂区间 · Disjoint dyadic intervals

## 中文

[BinaryCorrelation](source/BinaryCorrelation.lean) 仅导入 [LogCorrelation](source/LogCorrelation.lean)。下列定理在 `Barycenter.Correlation` 中。它们给出双点重心题相关的条件归约。未无条件证明下述均匀性，也未消去原题的所有例外。

### 条件与结论

令 $\theta(n)=1_{\mathbb P}(n)\log n$，$C_z=\prod_{p\le z}p/(p-1)$，$G_z(n)=C_z$ 当所有 $p\le z$ 都不整除 $n$，否则为零。乘积与筛选中的 $p$ 均为素数。对充分大的二次幂 $Y=2^k$，在 $\mathbb Z/(4Y+1)\mathbb Z$ 上用最小非负代表元定义

$$
f_{Y,z}(x)=
\begin{cases}
\theta(Y+x)-G_z(Y+x),&0\le x<Y,\\
0,&Y\le x\le4Y.
\end{cases}
$$

`BinaryWindow` 要求对每个自然数 $r$，存在阈值 $Y_0(r)$，使对每个二次幂 $Y\ge Y_0(r)$，可选取整数 $z\ge2$ 满足

$$
r\log\log Y\log z\le\log Y,\qquad
\|f_{Y,z}\|_{U^3}\le(\log Y)^{-r}.
$$

均匀性范数采用平均归一化。形式化定义用 $H=Y/4$ 的整数商，$Y\ge4$ 时 $4H=Y$，所以恰好只检验 $[2^k,2^{k+1})$，相邻区间无须共享筛级。`binary_iff_fourth`、`binary_iff_windows`、`binary_iff_log` 分别证明此条件与 `FourthCancellation`、`PolyWindows`、`LogWindow` 等价。`dyadic_of_binary` 由此推出 `DyadicUniformity`，原始 `DyadicUniformity` 直接反推上述条件仍有缺口。

`binary_pair` 还给出单个精度的转换。对任意自然数 $b$，只要上面两个不等式对 $r=82b+720$ 和全部充分大的二次幂 $Y$ 成立，就有 `PairMinor X b (20*b+220)` 对所有充分大的整数 $X$ 成立。此处 $X$ 无须是二次幂。记 $L=\log X$，$a=20b+220$，可剔除至多 $X/L^b$ 个位移。每个剩余的正偶数 $h<4\lfloor X/64\rfloor$ 都满足

$$
\left|\sum_{0\le n<10X}\theta(n)\theta(n+h)u^n\right|\le X/L^b
$$

对所有单位复数 $u$ 同时成立，频率排除 $u=\exp(2\pi i(j/q+\beta))$、$0\le j<q\le L^a$、$|\beta|\le L^a/X$ 的主弧，其中 $j,q$ 是整数。

### 为什么区间之间不用留余量

1. `binary_subdivision` 将 $H$ 选成二次幂且满足 $H L^{b+6}\le X\le2H L^{b+6}$。第 $i$ 块为 $[4Hi,4H(i+1))$。取 $v$ 为不超过 $i$ 的最大二次幂，`binary_cover` 证明整块包含在 $[Y,2Y)$ 中，$Y=4Hv$。对于 $i=2v-1$ 两个右端点恰好重合。
2. `inclusive_slice` 先截去至多一个平滑步长的尾部，再对留下的区间应用平移平均，尾部直接用一致界控制。`internal_small` 结合四次矩高峰控制，把整个区间的均匀性传到内部的任意一块，包括共用右端点的情形。
3. 用 `wide_two_minor` 同时控制不同筛级的粗筛乘积，再由 `pair_of_patches` 合并。首 64 块的贡献已计入原有误差预算。反向用 `LevelWindows` 在尺度 $16Y$ 上选取所需的窗口。

## English

[BinaryCorrelation](source/BinaryCorrelation.lean) uses [LogCorrelation](source/LogCorrelation.lean). The declarations are in `Barycenter.Correlation`. This is a conditional reduction for the central two-label barycenter problem. Neither the required uniformity nor the original pointwise four-prime claim is proved unconditionally here.

### Test and consequence

Use the prime logarithm weight $\theta$ and the normalized rough indicator $G_z$ defined above. For each natural $r$, `BinaryWindow` requires a threshold beyond which every power of two $Y=2^k$ has its own integer $z\ge2$ satisfying $r\log\log Y\log z\le\log Y$ and the normalized $U^3$ bound $\|f_{Y,z}\|_{U^3}\le(\log Y)^{-r}$. Here $f_{Y,z}$ is $\theta-G_z$ on $[Y,2Y)$ shifted to zero and padded by zeros in the group of order $4Y+1$. The integer quotient $H=Y/4$ obeys $4H=Y$ for every power of two $Y\ge4$. The intervals are disjoint and their sieve levels may differ.

The theorems `binary_iff_fourth`, `binary_iff_windows` and `binary_iff_log` establish equivalence with `FourthCancellation`, `PolyWindows` and `LogWindow` respectively. The implication `dyadic_of_binary` leads to `DyadicUniformity`. A derivation in the other direction from bare `DyadicUniformity` remains open here.

For each natural $b$, `binary_pair` uses a single accuracy $r=82b+720$ on all sufficiently large powers of two. It gives `PairMinor X b (20*b+220)` for every sufficiently large integer $X$. The displayed prime-pair estimate then holds simultaneously for all minor-arc unit phases after excluding up to $X/(\log X)^b$ shifts. The range is all remaining positive even $h<4\lfloor X/64\rfloor$. The major arcs above have denominator at most $(\log X)^{20b+220}$ and radius $(\log X)^{20b+220}/X$ in additive phase.

### Endpoint treatment

The proof selects a power of two $H$ with $H(\log X)^{b+6}\le X\le 2H(\log X)^{b+6}$. For block $i$, let $v$ be the largest power of two up to $i$. The whole block $[4Hi,4H(i+1))$ lies in the one interval $[Y,2Y)$ for $Y=4Hv$, even when their right endpoints agree. The lemma `inclusive_slice` removes a tail of at most one smoothing step, applies translation averaging on the rest and bounds the tail directly. Then `internal_small` transfers uniformity to the block using the fourth-moment peak estimate. The theorems `wide_two_minor` and `pair_of_patches` control cross-level products and join the blocks. The converse takes the needed interval from `LevelWindows` at scale $16Y$.

### 核验 · Verification

复验 `LogCorrelation` 及其导入链后，在相同的锁定工具链中，以 `-DwarningAsError=true -DautoImplicit=false` 复验 `BinaryCorrelation.lean`，检查文件末尾及各节的 `#print axioms`。显式输入仍是条件。

After checking `LogCorrelation` and its dependencies, run the pinned Lean toolchain on `BinaryCorrelation.lean` with `-DwarningAsError=true -DautoImplicit=false` and inspect the `#print axioms` statements. The audit leaves the explicit hypotheses in force.
