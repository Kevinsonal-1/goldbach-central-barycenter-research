# 双点重心的素数对小弧归约 · A minor-arc reduction for prime pairs

## 中文导读

这里研究[中央标签双点重心保持](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-gn11-central-barycenter)。在 Lean 中，以下归约的全部定理位于 `Barycenter.Correlation`。已无条件证明混合项抵消、主弧控制和粗筛模型的小弧控制。**真素数对的小弧估计等价于第 1e 节的单窗口条件 `LogWindow`，也可由统一筛级窗口输入 `PolyWindows` 推得。**这里没有给出无条件的窗口证明。下文列出的四素数推论允许例外。它们没有解决原题的逐点全称命题。

### 1. 剩余的精确输入

令 $X$ 为正整数，$L=\log X$，$H=\lfloor X/64\rfloor$，$\theta(n)=1_{\mathbb P}(n)\log n$，$e(t)=\exp(2\pi i t)$。定义主弧集合

$$
\mathfrak M_a(X)=
\left\{e(j/q+\beta)\ \middle|\ 0\le j<q,\quad
1\le q\le L^a,\quad |\beta|\le L^a/X\right\},
$$

其中 $j,q$ 为整数，无须互素。`PrimeCancellation` 要求对每个自然数 $b$，存在自然数 $a$，对每个充分大的 $X$，存在有限集 $E_X\subset\mathbb N$，使得 $|E_X|\le X/L^b$，并且

$$
\left|\sum_{0\le n<10X}\theta(n)\theta(n+h)u^n\right|
\le X/L^b
\quad
\left(0<h<4H,\quad 2\mid h,\quad h\notin E_X,\quad
 |u|=1,\quad u\notin\mathfrak M_a(X)\right).
$$

例外集先于频率选取，允许每个 $h$ 各自选择测试频率。$a$ 可以依赖 $b$。假设里不再出现筛级、粗筛模型、冯·曼戈尔特函数、素数幂、短窗口或 Gowers 范数。这里只给出充分条件，没有证明该条件比原始均匀性假设更容易获得。

### 1a. 更直接的无权有限统计量

[PlainCorrelation](source/PlainCorrelation.lean) 把上式中 $\theta(n)\theta(n+h)$ 换成 $1_{\mathbb P}(n)1_{\mathbb P}(n+h)$，称为 `PlainCancellation`。`prime_of_plain` 证明这一无权输入足以推出 `PrimeCancellation`。关键是只用小弧上的整段和，先经有限 Fourier 反演和短平移平均控制所有前缀。遇到移入主弧的频率时，平滑权的等比级数已经足够小。最后分部求和恢复两个对数因子。

[GridCorrelation](source/GridCorrelation.lean) 进一步给出两个等价的有限网格条件。令 $M=10X$，$0<h<4H$ 只取偶数，$k$ 遍历 $\mathbb Z/M\mathbb Z$。定义

$$
S_X(h,k)=\sum_{\substack{0\le n<M\\ n,\ n+h\in\mathbb P}} e(-kn/M),
\qquad
\mathcal I_a=\{(h,k)\ \mid\ e(-k/M)\notin\mathfrak M_a(X)\}.
$$

下列每条的量词分别是对每个自然数 $b$，存在自然数 $a$，对充分大 $X$ 成立。

- `FourthCancellation` 要求 $\sum_{(h,k)\in\mathcal I_a}|S_X(h,k)|^4\le X^5/L^b$。
- `PeakCancellation` 要求 $\#\{(h,k)\in\mathcal I_a\mid |S_X(h,k)|>X/L^b\}\le X/L^b$。这里数的是位移与频率的组合。

`fourth_iff_plain` 和 `peak_iff_plain` 证明两条分别等价于 `PlainCancellation`，允许改变各级指数。四次矩通过阈值计数控制高峰，高峰投影到位移轴后给出例外集。从网格恢复连续小弧用截短平移平均及两段几何和的 Parseval 估计。反向用每一行的二次矩及一致上界控制总四次矩。**这些是已证明的等价关系，本仓库尚无这三个条件的无条件 Lean 证明。接受 IntervalEstimate 时已由 FiberGap.consequences 得到。** `fourth_rows` 与 `fourth_third` 可以只接受第一条有限统计量为输入。

### 1b. 从同一筛级的短窗口得到无权四次矩

[PolyWindows](source/PolyWindows.lean) 给出另一个可对接的输入。对任意自然数 $A\ge1,r\ge0$，应存在自然数 $B$，使对所有充分大 $X$ 都能选取**共同的** $H_0,z,\delta$ 满足

$$
0<H_0,\qquad H_0 L^A\le X\le 2H_0 L^A,\qquad
16\le z\le L^B,\qquad C_z\le 2L,\qquad 0\le\delta L^r\le1.
$$

这里 $H_0,z$ 为自然数，$\delta\ge0$。在所有整数 $5H_0+1\le J\le16X+H_0$ 上，令 $f$ 为 $\theta-G_z$ 在 $[J-H_0,J+3H_0)$ 上取值后补零至 $16H_0+1$ 阶循环群的函数，要求 $\|f\|_{U^3}\le\delta$，采用平均归一化。$C_z,G_z$ 的定义见下一节。这个条件要同时控制一批相同长度的窗口，筛级 $z$ 只需有对数幂上界和常数下界。

[WindowCorrelation](source/WindowCorrelation.lean) 证明 `PolyWindows` 单独推出 `PrimeCancellation`、`FourthCancellation`、`PeakCancellation` 和 `DyadicUniformity`，对应 `prime_of_windows`、`fourth_of_windows`、`peak_of_windows`、`dyadic_of_windows`。因此，走该路线时无须再附加素数对估计。`fourth_iff_prime` 给出了带权条件与无权四次矩条件的双向转换。这里仍需供应窗口输入，不能把这种蕴含读成无条件素数对定理。

核心论证可分为三步。

1. 对实函数 $F,G$，令 $M(g)=\sum_d(\sum_xg(x)g(x+d))^2$。将加法平行四边形按两条边分组，Cauchy 不等式给出
   $$
   \left(\sum_h M(F(\cdot)G(\cdot+h))\right)^2
    \le \mathrm{cube}(F)\,\mathrm{cube}(G).
   $$
   因此在混合乘积中只需一侧有小 $U^3$ 范数，另一侧只要有界。
2. 对要求的素数对精度 $b$，用 $A=b+6,r=4b+20$。将 $h$ 除以 $4H_0$，商和余数把每个移位块恰好分成不跨界、跨界的两项。忽略最初两块与末尾不足一块的部分，其总长度至多 $12H_0$。合并各块对的高代价位移，得到长段上 $(\theta-G_z)\theta$ 和 $G_z(\theta-G_z)$ 两种移位相关的抵消。
3. `poly_rough` 把粗筛小弧估计推广到任意 $2\le z\le L^B$ 且 $C_z\le2L$ 的筛级。三项相加得到 `PrimeCancellation`。用反向分部求和去除对数权，再应用有限网格等价关系。

### 1c. 原始倍增窗口的双向刻画

[LocalCorrelation](source/LocalCorrelation.lean) 直接刻画 `DyadicUniformity`。这里恢复 $H=\lfloor X/64\rfloor$。给定任意 $H>0$、起点 $a\in\mathbb N$ 和实权 $w$，令 $N=16H+1$，$f(x)=w(a+x)$ 对 $0\le x<4H$ 成立，其他位置补零。定义

$$
A_h(w)=\sum_{k=0}^{N-1}\left|\sum_{a\le n<a+4H-h}
 w(n)w(n+h)e(kn/N)\right|^4.
$$

`local_exact` 证明了有限恒等式，零位移只需校正一次。

$$
N^5\|f\|_{U^3}^8+A_0(w)=2\sum_{0\le h<4H}A_h(w).
$$

以下两个条件分别与 `DyadicUniformity` 等价，允许改变指数。对每个自然数 $b$ 和所有充分大的 $X$，选取一个共同的 $z\ge2$，满足 $z^{82}\le H$ 且 $C_z\le2L$。取 $w=\theta-G_z$，要求对所有 $2X\le4(J-H-1)$、$J\le8X$ 的窗口，起点 $a=J-H$，满足相应的界。

- `window_iff_dyadic` 对应 $\sum_{0\le h<4H}A_h(w)\le N^5/L^b$。
- `peak_window_iff_dyadic` 允许每个窗口剔除至多 $H/L^b$ 个位移。对剩余的所有 $0\le h<4H$ 和所有 $|u|=1$，相应的和 $\left|\sum_{a\le n<a+4H-h} w(n)w(n+h)u^n\right|$ 至多 $H/L^b$。

这两条等价关系只用原始窗口范围。它们保留了 $G_z$，也允许不同窗口有不同例外集。要从中推出上一节的长段无权估计，还要处理跨尺度筛级以及演算中出现的不同长度。

### 1d. 每个尺度只需一个窗口

[SingleCorrelation](source/SingleCorrelation.lean) 补上了前述跨尺度传递，条件是筛级具备适当上界。新条件 `SingleWindow` 要求对每个自然数 $r$，存在自然数 $B$，对充分大的每个整数 $Y$，存在 $2\le z\le(\log Y)^B$ 使

$$
\left\|(\theta-G_z)\,1_{[Y,Y+4H_Y)}\right\|_{U^3}\le(\log Y)^{-r},
\qquad H_Y=\lfloor Y/64\rfloor .
$$

将左端平移至 0 后在 $16H_Y+1$ 阶循环群补零。每个 $Y$ 仅测试这个窗口，筛级可以逐个选。`PolyDyadic` 是给第 1c 节的 `DyadicUniformity` 增加上界 $z\le(\log X)^B$，其中 $B$ 可依赖精度。`LevelWindows` 要求对任给精度与预设下限 $U$，可取一个 $D\ge U$，对充分大 $X$、所有满足 `Level (16*X) z k D` 的筛级和所有 $J\le8X$ 都有相应的均匀性。`single_iff_fourth`、`poly_iff_fourth`、`level_iff_fourth` 与 `windows_iff_fourth` 分别证明这三个条件和第 1b 节的 `PolyWindows` 都与 `FourthCancellation` 等价。`single_rows`、`single_third` 只需最上面的单窗口输入。

核心在于允许不同块使用不同筛级。`two_minor` 用一组统一的绝对值上界控制筛展开的尾项。由此同一个例外位移集同时适用于所有 $2\le z\le Z$、$0\le y\le Z$ 的 $G_z(n)G_y(n+h)$、全部前缀和小弧频率，其中 $Z$ 为按精度选出的 `Level` 筛级。`restrict_small` 借局部四次矩、高峰控制和平移平滑，把单个原尺度窗口裁短。`pair_of_patches` 在 $4H_0$ 长的等长块上拼接这些结果，其中 $H_0$ 量级为 $X/L^{b+6}$。首 64 块直接估计。反向由 `level_windows` 保留长段估计对应的全部合适筛级，再由 `windows_of_level` 用尺度 $3X$ 的窗口覆盖较短的目标区间。

只有原来的 $z^{82}\le H$ 时，这里的截断展开尚不足以保证每个对数幂的精度。原始 `DyadicUniformity` 直接推出 `FourthCancellation` 仍未证明。

### 1e. 放宽筛级上界并固定主弧指数

[LogCorrelation](source/LogCorrelation.lean) 将第 1d 节的上界进一步放宽。`LogWindow` 要求对任意自然数 $r$ 和每个充分大的整数 $Y$，存在 $z\ge2$ 满足

$$
r\log\log Y\log z\le\log Y,\qquad
\left\|(\theta-G_z)\,1_{[Y,Y+4H_Y)}\right\|_{U^3}\le(\log Y)^{-r}.
$$

仍按第 1d 节平移补零。对固定的 $r>0$，上限为 $\exp(\log Y/(r\log\log Y))$。例如 $z=\lfloor\exp(\sqrt{\log Y})\rfloor$ 在充分大时满足这个**大小条件**，是否同时满足均匀性还须证明。$r=0$ 时不对筛级另加限制。

- `log_iff_fourth` 证明 `LogWindow` 与 `FourthCancellation` 等价。`fixed_iff_prime` 证明第 1 节中允许随 $b$ 任意选择的主弧指数 $a$ 可以固定成 $20b+220$，仍与 `PrimeCancellation` 等价。
- `sharp_pair` 提供只用一个精度的推论。对指定的自然数 $b$，只要上面的输入对 $r=82b+720$ 及每个充分大 $Y$ 成立，就能在每个充分大 $X$ 上得到 `PairMinor X b (20*b+220)`。各下界可依赖 $b$。这些显式指数来自本证明，没有声称最优。
- `gain_linear` 把粗筛因子界改为 $C_z\le16e\log z$（$z\ge16$）。其证明把 $\sum_{16<p\le z}1/(p-1)$ 拆成既有的素数倒数和与一个由望远镜求和控制的修正项。`gain_clamp` 给出 $z^{48}\le Y$、$z\ge2$、$\log Y\ge16$ 时 $C_z\le\log Y$。
- `wide_two_minor` 在所有满足筛展开截断预算的筛级中取最大者 $Z$。对较小的两个筛级仍可共用同一例外位移集。此前每个窗口需要的筛级上界就只用于控制展开长度和粗筛因子。这个办法仍未覆盖常数次幂上限 $z^{82}\le H$ 的完整范围。

### 1f. 供父项相关估计使用的单个循环群函数

[LargeLift](source/LargeLift.lean) 与 [ScaledLift](source/ScaledLift.lean) 把均匀性传到 $N=128t+1$ 阶循环群。以 `PolyWindows` 为输入，对任给自然数 $d,U$，存在 $b\ge U$，在每个充分大的 $t$ 上，对所有满足 `Level (8192*t) z k (8*b+400)` 的 $z,k$，下列两种函数都满足 $\|f\|_{U^3}\le(\log t)^{-d}$。

1. `largeLift t z` 在 $0\le n<32t$ 上取 $\theta(n)-G_z(n)$，其余为零。对应 `largeLift_even`、`largeLift_at`。
2. `scaledLift t z` 取前者乘以 $-C_z^{-1}$。转成复数后在 $0\le n\le16t$ 上等于 `rwgt z.primesLE n - pwgt z n`。对应 `scaledLift_windows`、`scaledLift_at`、`scaledLift_small`。

两种结论可取同一 $b$，第二种直接由第一种的缩放证明。将第 1d 节的 `LevelWindows` 用在尺度 $512t$，取 $J=0$，就得到所需的长窗口。筛级指数的匹配使用恒等式 $9(20(2s+1)+120)+36=8(45s+112)+400$。

### 2. 已经证明的消项步骤

写 $C_z=\prod_{p\le z}p/(p-1)$，$G_z(n)=C_z1_{\forall p\le z,\ p\nmid n}$，$D_z(n)=\Lambda(n)-G_z(n)$，所有乘积和避除条件只遍历素数。令 $w_b=H/L^{2b}$，$\tau_b=X/L^{2b+1}$。下表中每个固定 $b$ 的结论都对充分大的 $X$ 成立。`Level` 指 `RoughFourier` 中的筛级条件，`level_exists` 保证可选取这种筛级。

| 模块 | 无条件成立的内容 |
| --- | --- |
| [ShiftedCorrelation](source/ShiftedCorrelation.lean) | `cube_fourier` 给出有限循环群上的精确四次矩恒等式。`subinterval` 以平移平均和 Parseval 控制长度至多 $4H$ 且右端留有 $H$ 余量的子段的线性指数和。`prime_sum_cost` 显式控制去除高次素数幂的代价。 |
| [PureCorrelation](source/PureCorrelation.lean) | 在 `Level (16*X) z k (9*b+36)` 下，`cross_level` 与 `two_cross` 同时控制 $D_z(n)G_z(n+h)$ 和 $G_z(n)D_z(n+h)$。对 $0\le h<X$，去掉至多 $w_b/2$ 个位移，两项各自在 $0\le n<10X$ 上对所有单位相位的和的模均至多 $w_b/4$。 |
| [MinorCorrelation](source/MinorCorrelation.lean) | 同一筛级下，`major_uniform` 对 $D_z(n)D_z(n+h)$ 的全部主弧相位给出上界 $2\tau_b$，至多例外 $\tau_b$ 个 $0\le h<X$。`net_uniform` 另允许预先选择任意基数至多 $L^{12b+58}$ 的单位相位集合，在至多 $\tau_b$ 个例外位移外同时给出上界 $\tau_b$。 |
| [PrimeCorrelation](source/PrimeCorrelation.lean) | 令 $r=20b+120$。在 `Level (16*X) z k (9*r+36)` 下，`rough_minor_event` 对 $G_z(n)G_z(n+h)$ 的全部 $\mathfrak M_r(X)$ 外单位相位给出上界 $2\tau_b$，至多例外 $\tau_b$ 个 $0\le h<X$。 |

每一行的例外集允许依赖相应参数。归约通过增大指数、合并有限多个例外集得到所需界。具体做法有以下三点。

1. 对实值 $f$，采用非归一化 Fourier 变换。在 $N$ 阶循环群上，
   $N\,\mathrm{cube}(f)=\sum_{h,k}|\widehat{f(\cdot)f(\cdot+h)}(k)|^4$。把长段上的移位估计转到所有所需短窗口时，不逐窗累计例外。
2. 混合项的四次矩涉及加法平行四边形。逐素数计算四个点的禁余类个数，把局部允许因子拆成线性同余指示函数。`Envelope.localFactor` 每个素数至多付出 $1+9/p$，乘积至多 $C_z^9$。`lamp_approx` 处理四点粗筛密度误差，也包含某个素数禁满全部余类的情形。
3. 粗筛模型的小弧估计按素因子集合的基数截断容斥，选择 $L^{4b+24}\le2^t\le L^{4b+25}$。对位移求和把两个尾项的代价分开。截断部分按最小公倍数分组，每个模数至多对应 $(2^t)^4$ 对集合，单个剩余类的指数和与相同模数的倍数列相比，模的上界只多 $1$。最后应用已有的第一类双线性指数和界。

### 3. 有条件的四素数推论

`dyadic_of_prime` 把 `PrimeCancellation` 送入 `DyadicUniformity`。`prime_rows` 的结论是，对任意固定自然数 $a,b$，存在 $D>0$，对每个充分大的 $X$，在 $[2X,4X]$ 内至多去掉 $DX/L^b$ 行。其余每个偶数 $n$ 有至少 $X/(8L^2)$ 个中央素数父项 $p$，即 $p,n-p$ 都是素数且 $n\le4p\le3n$。其中至多允许比例 $L^{-a}$ 的父项例外。

对其余父项同时取 $e=0,1$ 和 $d=-3,\ldots,3$。写 $m=2n+2e$、$A=2p+e+d$。若 $3\mid m$ 或 $2A\equiv m\pmod3$，则满足

$$
q+r=2A,\qquad q\ne r,\qquad m\le4q\le3m,\qquad
4\le |A-r|<4+H
$$

且 $q,m-q,r,m-r$ 均为素数的有序对数严格大于 $\exp(-40)H/(64L^4)$。若局部条件失效，该带内无解，整个固定目标至多一解。`prime_third` 还推出，在区间全部偶数中，有中央素数父项且每个这样的父项在 $e=1$ 时都无法把误差压到 $1$ 以内的行所占比例趋于 $1/3$。

### 4. 核验与来源

依次复验上表所列的四个模块，再复验 `PlainCorrelation`、`GridCorrelation`、`PolyWindows`、`WindowCorrelation`、`LocalCorrelation` 和 `SingleCorrelation`，最后复验 `LogCorrelation`、`LargeLift`、`ScaledLift`。它们沿用项目中的方框均匀性、筛法、素数 Fourier 近似和二元平均估计。接口 `RoughFourier` 的原始解析数论依赖使用经过项目适配的 [AnalyticNumberTheory-Lean](https://github.com/lixiang90/AnalyticNumberTheory-Lean)，保留对应 Apache 2.0 归属。`PureCorrelation` 的 Mertens 上界沿用同一研究中的 `BVMertens` 证明。使用项目锁定的 Lean 环境，每个模块在其导入项可用后以 `-DwarningAsError=true -DautoImplicit=false` 编译，检查各 `#print axioms` 输出。标准公理审计不消除定理签名中明写的假设。此路线没有把任何外部的短区间均匀性定理当作 Lean 公理。

---

## English guide

The target is [central two-label barycenter preservation](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-gn11-central-barycenter). All named declarations below are in `Barycenter.Correlation` unless attributed to an imported module. The proofs establish cancellation for the mixed terms, major arcs of the balanced correlation and minor arcs of the rough model. **The prime-pair estimate is equivalent to the single-window condition `LogWindow` in Section 1e. The common-level input `PolyWindows` also suffices.** Both window inputs remain hypotheses here. The resulting four-prime theorems allow exceptional sets. The pointwise problem remains open here.

### 1. Exact input

Use $X,L,H,\theta,e$ and $\mathfrak M_a(X)$ from Section 1 above. For each natural $b$ there must exist a natural $a$ such that for all sufficiently large $X$ there is a finite $E_X\subset\mathbb N$ with $|E_X|\le X/L^b$. For every positive even $h<4H$ outside this set and every complex unit $u\notin\mathfrak M_a(X)$ the required bound is

$$
\left|\sum_{0\le n<10X}\theta(n)\theta(n+h)u^n\right|\le X/L^b.
$$

The exceptional set is chosen before the frequencies, so a different frequency may be tested for each shift. The arc exponent $a$ may depend on $b$. The input involves only genuine prime pairs. This is a sufficient condition. The proof does not compare its difficulty with that of the original uniformity input.

### 1a. Unweighted finite tests

[PlainCorrelation](source/PlainCorrelation.lean) replaces both $\theta$ factors with prime indicators in the input. `prime_of_plain` shows that this `PlainCancellation` condition implies `PrimeCancellation`. Short translation averages and finite Fourier inversion control every prefix from full-length minor-arc sums. A geometric-series bound handles frequencies shifted into major arcs. Abel summation then restores the two logarithms.

[GridCorrelation](source/GridCorrelation.lean) uses the grid $M=10X$ and the unweighted $S_X(h,k)$ on $\mathcal I_a$ defined in Section 1a above. Each test separately quantifies over every natural $b$, some natural $a$ and all sufficiently large $X$.

- `FourthCancellation` asks for $\sum_{(h,k)\in\mathcal I_a}|S_X(h,k)|^4\le X^5/L^b$.
- `PeakCancellation` asks for at most $X/L^b$ individual shift-frequency pairs in $\mathcal I_a$ with $|S_X(h,k)|>X/L^b$.

`fourth_iff_plain` and `peak_iff_plain` prove equivalence with `PlainCancellation` after adjusting the exponents. The fourth moment bounds the peak count. Projecting the peaks onto the shift coordinate gives the exceptional shifts. To pass from the grid to continuous phases, the proof uses a truncated translation average and Parseval for two geometric sums. Conversely, a row-wise second moment together with the uniform bound controls the fourth moment. **The equivalences are proved. No unconditional Lean proof of these three conditions is given. FiberGap.consequences derives them from the external interval estimate.** `fourth_rows` and `fourth_third` take the fourth-moment hypothesis alone.

### 1b. A common sieve level on shorter windows

[PolyWindows](source/PolyWindows.lean) is an alternative input. For each natural $A\ge1,r\ge0$ there must be a natural $B$ such that for all sufficiently large $X$ a single choice of $H_0,z,\delta$ satisfies the bounds displayed in Section 1b above. For every integer $5H_0+1\le J\le16X+H_0$, restrict $\theta-G_z$ to $[J-H_0,J+3H_0)$ and pad it with zeros in the cyclic group of order $16H_0+1$. Its normalized $U^3$ norm must be at most $\delta$. The common level $z$ has a polylogarithmic upper bound and only a constant lower bound.

[WindowCorrelation](source/WindowCorrelation.lean) proves `prime_of_windows`, `fourth_of_windows`, `peak_of_windows` and `dyadic_of_windows`. Thus `PolyWindows` suffices by itself for all the prime-pair and dyadic inputs above. `fourth_iff_prime` gives both directions between the weighted input and the unweighted fourth moment. These implications still require the window input to draw conclusions about the primes.

The mixed Cauchy inequality displayed above groups additive parallelograms by their two edge lengths. Only one factor must have small $U^3$ norm, while the other can be bounded trivially. For target exponent $b$ the proof uses $A=b+6$ and $r=4b+20$. Division of $h$ by $4H_0$ splits each translated block into two pieces at its boundary. The first two blocks and the terminal fragment have combined length at most $12H_0$. Controlling the exceptional shifts for all block pairs bounds both mixed terms involving $\theta-G_z$. Finally `poly_rough` controls the rough model off major arcs for arbitrary $2\le z\le L^B$ with $C_z\le2L$. Inverse Abel summation removes the logarithms, and the grid equivalences finish the transfer.

### 1c. Two-way tests on the original dyadic windows

[LocalCorrelation](source/LocalCorrelation.lean) characterizes `DyadicUniformity` itself. For arbitrary $H>0$, start $a\in\mathbb N$ and real $w$, let $N=16H+1$ and pad $w(a+x)$ on $0\le x<4H$ by zeros to obtain $f$ on the cyclic group. With the fourth moment $A_h(w)$ above, `local_exact` proves the finite identity $N^5\|f\|_{U^3}^8+A_0(w)=2\sum_{0\le h<4H}A_h(w)$. The correction accounts for the zero shift.

Now set $H=\lfloor X/64\rfloor$. For every natural $b$ and every sufficiently large $X$, choose a common $z\ge2$ with $z^{82}\le H$ and $C_z\le2L$. Put $w=\theta-G_z$. Each of the following conditions on all windows $2X\le4(J-H-1)$, $J\le8X$, $a=J-H$ is separately equivalent to `DyadicUniformity` after adjusting exponents.

- `window_iff_dyadic` uses $\sum_{0\le h<4H}A_h(w)\le N^5/L^b$.
- `peak_window_iff_dyadic` excludes up to $H/L^b$ shifts per window. For every remaining $0\le h<4H$ and all $|u|=1$ the sum $\left|\sum_{a\le n<a+4H-h} w(n)w(n+h)u^n\right|$ must be at most $H/L^b$.

Both tests retain $G_z$ and permit window-dependent exceptional sets. Transferring these local equivalences to a full-length unweighted test requires care with sieve levels across scales and the change in window lengths.

### 1d. One anchored interval at each scale

[SingleCorrelation](source/SingleCorrelation.lean) handles different levels across scales under a sieve-size bound. `SingleWindow` asks that for each natural $r$ there be a natural $B$ such that every sufficiently large integer $Y$ admits its own $2\le z\le(\log Y)^B$ for which the single interval $[Y,Y+4\lfloor Y/64\rfloor)$ satisfies the displayed $U^3$ bound above. Shift its start to zero and pad to order $16\lfloor Y/64\rfloor+1$. `PolyDyadic` adds the upper bound $z\le(\log X)^B$ to `DyadicUniformity`, with $B$ depending on accuracy. `LevelWindows` allows a prescribed threshold $U$ and requires some $D\ge U$ such that all `Level (16*X) z k D` and all $J\le8X$ satisfy the desired uniformity for sufficiently large $X$. The theorems `single_iff_fourth`, `poly_iff_fourth`, `level_iff_fourth` and `windows_iff_fourth` prove that these three inputs and `PolyWindows` are each equivalent to `FourthCancellation`. The two applications `single_rows` and `single_third` need only the one-window input.

In `two_minor` an absolute upper bound for the truncated sieve tail yields a single exceptional set of shifts for the mixed models $G_z(n)G_y(n+h)$, simultaneously over $2\le z\le Z$, $0\le y\le Z$, all prefixes and all minor-arc frequencies. Here $Z$ has a suitable `Level`. The proof of `restrict_small` cuts an anchored window down to a smaller one using fourth moments, peak bounds and smoothing by translations. The theorem `pair_of_patches` joins the resulting equal blocks of length $4H_0$, $H_0$ of order $X/L^{b+6}$, using trivial bounds on the first 64 blocks. Conversely `level_windows` retains every admissible sieve level in the long-sum argument, and `windows_of_level` cuts windows from scale $3X$ down to the target lengths.

With only the original bound $z^{82}\le H$, this truncation argument does not yet give arbitrary logarithmic savings. The implication from bare `DyadicUniformity` to `FourthCancellation` remains open here.

### 1e. Enlarging the sieve range and fixing the major arcs

[LogCorrelation](source/LogCorrelation.lean) admits a larger level at each anchor. `LogWindow` asks for every natural $r$ and every sufficiently large integer $Y$ for a $z\ge2$ with $r\log\log Y\log z\le\log Y$ and the single padded $U^3$ bound in Section 1d. For fixed $r>0$ the ceiling is $\exp(\log Y/(r\log\log Y))$. For instance, $\lfloor\exp(\sqrt{\log Y})\rfloor$ eventually meets the **size constraint**. The required uniformity at that level would still need proof. For $r=0$ the size condition places no further restriction.

- `log_iff_fourth` proves equivalence with `FourthCancellation`. By `fixed_iff_prime` the free exponent $a$ in Section 1 may be set to $20b+220$ while retaining equivalence with `PrimeCancellation`.
- `sharp_pair` needs just one accuracy. For a given natural $b$, the input at $r=82b+720$ for every sufficiently large $Y$ gives `PairMinor X b (20*b+220)` for every sufficiently large $X$. The thresholds may depend on $b$. The proof gives these exponents without an optimality claim.
- `gain_linear` proves $C_z\le16e\log z$ for $z\ge16$. The proof splits the sum of $1/(p-1)$ over $16<p\le z$ into the known prime reciprocal sum plus a correction bounded by a telescoping series. `gain_clamp` gives $C_z\le\log Y$ for $z^{48}\le Y$, $z\ge2$ and $\log Y\ge16$.
- `wide_two_minor` takes the largest sieve level $Z$ satisfying the truncation bounds. A common exceptional set works for every pair of smaller levels. The ceiling controls the truncation length and the normalization factor. This argument still falls short of the full range $z^{82}\le H$.

### 1f. A single cyclic function for correlations of parent labels

[LargeLift](source/LargeLift.lean) and [ScaledLift](source/ScaledLift.lean) give functions on the cyclic group of order $128t+1$. Assume `PolyWindows`. For every pair of natural numbers $d,U$ there is a $b\ge U$ such that for all sufficiently large $t$ and all $z,k$ satisfying `Level (8192*t) z k (8*b+400)`, both functions below have $U^3$ norm at most $(\log t)^{-d}$.

1. `largeLift t z` is $\theta(n)-G_z(n)$ for $0\le n<32t$ and zero elsewhere. See `largeLift_even` and `largeLift_at`.
2. `scaledLift t z` multiplies this function by $-C_z^{-1}$. After casting to complex values it agrees with `rwgt z.primesLE n - pwgt z n` for $0\le n\le16t$. See `scaledLift_windows`, `scaledLift_at` and `scaledLift_small`.

Both conclusions use the same $b$ because the second follows by scaling the first. Apply `LevelWindows` at scale $512t$ and $J=0$ to obtain the long interval. The identity $9(20(2s+1)+120)+36=8(45s+112)+400$ matches the required sieve exponent.

### 2. Unconditional steps and proof index

Use $C_z,G_z,D_z,w_b,\tau_b$ as defined in Section 2 above. The bounds hold for each fixed natural $b$ and all sufficiently large $X$. `Level` and `level_exists` come from the project's `RoughFourier` module.

- [ShiftedCorrelation](source/ShiftedCorrelation.lean) proves `cube_fourier` on finite cyclic groups with unnormalized Fourier transforms. `subinterval` obtains control for intervals of length at most $4H$ with $H$ room at the right by translation averaging and Parseval. `prime_sum_cost` bounds the cost of removing higher prime powers.
- [PureCorrelation](source/PureCorrelation.lean) proves `cross_level` and `two_cross` at `Level (16*X) z k (9*b+36)`. Outside at most $w_b/2$ shifts $0\le h<X$, the two correlations $D_z(n)G_z(n+h)$ and $G_z(n)D_z(n+h)$ each have exponential sums of modulus at most $w_b/4$ over $0\le n<10X$ for all complex unit phases. The fourth moment is a sum over additive parallelograms. The local factor costs at most $1+9/p$ by `Envelope.localFactor`, hence at most $C_z^9$ in total. `lamp_approx` includes the case when a prime excludes every residue.
- [MinorCorrelation](source/MinorCorrelation.lean) proves `major_uniform` at the same level. The sum for $D_z(n)D_z(n+h)$ is bounded by $2\tau_b$ on all of $\mathfrak M_b(X)$, apart from at most $\tau_b$ shifts. `net_uniform` gives the bound $\tau_b$ simultaneously on any prescribed set of at most $L^{12b+58}$ unit phases, with at most $\tau_b$ exceptional shifts.
- [PrimeCorrelation](source/PrimeCorrelation.lean) takes $r=20b+120$. At `Level (16*X) z k (9*r+36)`, `rough_minor_event` bounds the sum for $G_z(n)G_z(n+h)$ by $2\tau_b$ outside $\mathfrak M_r(X)$ with at most $\tau_b$ exceptional shifts. Inclusion-exclusion is truncated by the cardinality of the prime sets, with $L^{4b+24}\le2^t\le L^{4b+25}$. Averaging over shifts separates the tails. Grouping the remaining terms by least common multiple costs at most $(2^t)^4$ pairs per modulus. Each progression contributes at most the modulus of the corresponding sum over multiples plus one. A Type I exponential-sum estimate completes the argument.

The exceptional sets may differ between steps. The final proof adjusts the exponents and takes finite unions.

### 3. Conditional conclusions

`dyadic_of_prime` proves `DyadicUniformity` from `PrimeCancellation`. Given natural $a,b$, `prime_rows` gives a constant $D>0$ such that for every sufficiently large $X$, outside at most $DX/L^b$ rows of $[2X,4X]$, every even $n$ has at least $X/(8L^2)$ central prime parents. These are the $p$ for which $p,n-p$ are prime and $n\le4p\le3n$. At most a fraction $L^{-a}$ of the parents of such a row may be exceptional.

For every remaining parent the assertion holds simultaneously for $e=0,1$ and $d=-3,\dots,3$. With $m=2n+2e$ and $A=2p+e+d$, the local condition is $3\mid m$ or $2A\equiv m\pmod 3$. When it holds, more than $\exp(-40)H/(64L^4)$ ordered pairs satisfy the displayed constraints in Section 3 above and all four entries $q,m-q,r,m-r$ are prime. When it fails, the specified band is empty and the entire fixed target admits at most one ordered pair. `prime_third` gives a limiting proportion of $1/3$ among all even rows for rows having at least one central prime parent and no such parent attaining error at most one for $e=1$.

### 4. Verification and provenance

Check the four modules in Section 2 after their project imports are available, followed by `PlainCorrelation`, `GridCorrelation`, `PolyWindows`, `WindowCorrelation`, `LocalCorrelation` and `SingleCorrelation`. Finish with `LogCorrelation`, `LargeLift` and `ScaledLift`. Use the pinned Lean toolchain with `-DwarningAsError=true -DautoImplicit=false` and inspect the `#print axioms` lines. The analytic estimates used through `RoughFourier` include project adaptations of [AnalyticNumberTheory-Lean](https://github.com/lixiang90/AnalyticNumberTheory-Lean) under Apache 2.0. The Mertens bound in `PureCorrelation` reuses the parallel `BVMertens` proof. The audit of foundational axioms leaves the explicit hypotheses in the theorem statements in force. No external short-interval uniformity theorem is installed as a Lean axiom here.
