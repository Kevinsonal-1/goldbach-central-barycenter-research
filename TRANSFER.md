# 从短区间均匀性到四素数和符号差 / The short-interval input and signed counts

**状态**　这是有明确外部输入的推论。证明中唯一从下述预印本索取的命题为 [Transfer.IntervalEstimate](source/IntervalEstimate.lean)。它作为参数出现，不在 Lean 公理表中。本文的条件性结论不用于宣称解决全称猜想。

## 算术输入

取 Joni Teräväinen, [Quantitative Gowers uniformity of the primes in intervals of length $X^{5/8+\varepsilon}$](https://arxiv.org/abs/2610.03707v2)，版本 2，[定理 1.1](https://arxiv.org/pdf/2610.03707v2#page=2)，$k=3,\varepsilon=1/8$。所需的专门形式如下。存在正常数 $c,C$ 使充分大的整数 $Y$、长度 $T=4H$ 及整数筛界 $z$ 满足

$$Y^3\le T^4,\quad T\le Y,\quad 2\le z\le \exp((\log Y)^{1/10})$$

时，在 $I=(Y,Y+T]$ 有

$$\|\Lambda-G_z+w\|_{U^3(I)}
 \le C\big(z^{-1/32}+\exp(-(\log Y)^c)\big).$$

$G_z$ 在没有不超过 $z$ 的素因子的数上取 $C_z=\prod_{\ell\le z,\ \ell\text{ prime}}\ell/(\ell-1)$，其余取零。无例外实零点时取 $w=0$。有例外时，原文模型给出 $w(n)=G_z(n)\chi(n)n^{\beta-1}$。在 Lean 的 [correction](source/ZeroPoint.lean) 中只要求存在非主实特征、模数 $2\le q\le z$ 和实零点 $\beta$，使每个 $n\ge1$ 都有 $|w(n)|\le C_z n^{\beta-1}$。这比指定修正函数的每个值所需的信息更少。

该文第 1 页将区间范数定义成零延拓后的整数范数除以区间指示函数的范数。写 $J=Y+H+1$。取八次方，移去分母，选取基点和三个相邻顶点作为自由整数，即得 [integerCube](source/IntegerCube.lean) 中的有限和。其余四个下标为 $b+c-a,b+d-a,c+d-a,b+c+d-2a$，越界取零。此处解释引用定理与代码的对应关系，预印本的证明未在仓库中形式化。

## Lean 已核验的推导

* [ShortScale](source/ShortScale.lean) 与 [IntervalEstimate](source/IntervalEstimate.lean) 在指定精度 $r$ 下使用 $z=\lceil(\log X)^{32(r+1)}\rceil$。对全部 $X\le Y^2$ 同时处理筛界和指数衰减，对同时满足 $Y\le16X$、$4H\le Y$ 和 $Y^3\le(4H)^4$ 的相应窗口，吸收 $C$ 后得到 [ShortInput](source/ShortInput.lean)。
* [UnwrapCube](source/UnwrapCube.lean) 和 [CubeLift](source/CubeLift.lean) 核对 $M=16H+1$ 阶循环群上的有符号八顶点和与整数和完全相同。区间指示函数的整数和至多 $M^4$。
* [ZeroPoint](source/ZeroPoint.lean) 与 [ZeroDecay](source/ZeroDecay.lean) 调用有证明的 Siegel 实零点界。在 $q\le z\le(\log X)^B$ 时取指数 $1/(2B)$。对 $X\le n^2$ 得 $n^{\beta-1}\le\exp(-c_B\sqrt{\log X}/2)$。这一步及渐近起点不提供可用数值阈值。
* [WindowSupport](source/WindowSupport.lean) 扣去真素数高次幂的贡献。[CubeStability](source/CubeStability.lean) 对逐点绝对值至多 $U$ 的两个函数给出八顶点和的差界 $8M^3 U^7\sum_x|f(x)-g(x)|$。[CubeBudget](source/CubeBudget.lean) 及 [exchange](source/CorrectedWindows.lean) 把输入精度 $r+1$ 转成输出精度 $r$。
* [dyadic_from_interval 与 poly_from_interval](source/IntervalEstimate.lean) 同时导出固定比例的 DyadicUniformity 和 [PolyWindows](source/PolyWindows.lean)。后者为每个 $A\ge1$ 选择 $H$ 使 $H\log^A X\le X\le2H\log^A X$，一个筛界同时适用于全部 $5H+1\le J\le16X+H$。详见 [两个尺度的核对](source/VariableScale.lean) 和 [频率路线](CORRELATION.md)。

## 精确量词与局限

设 $L=\log X$。由 [FiberGap.rows](source/IntervalBridge.lean) 和上述条件，对每对固定自然数 $a,b$，存在 $D>0$，充分大时在 $[2X,4X]$ 里至多删去 $DX/L^b$ 行。对余下每个偶数 $n$，中央父素数对的有序首标签至少有 $X/(8L^2)$ 个。至多再删去该行 $L^{-a}$ 比例的父标签。对每个保留的 $p$，同时有以下结论。

1. 两个分支 $e=0,1$ 以及每个 $0\le j\le6$ 满足 $m=2n+2e,\ y=4p+2e+2j-6$ 和 $3\mid m$ 或 $y\equiv m\pmod3$ 的合规目标，均可使用 [EveryLevel](source/EveryLevel.lean)。对同一个目标和每个 $0\le t\le\lfloor X/2\rfloor^{12}$，以 [Parity](source/ParityCore.lean) 的严格 P₂ 候选定义 $T,S$，有

$$T(t,m,y)-S(t,m,y)>\frac{\exp(-40)X}{4096 L^4}.$$

   这里 $t$ 是严格筛选门槛，要求第四项的每个素因子满足 $\ell^{12}>t$。固定和时 $q$ 决定 $r$，带宽内的解满足 $m-r>X/2$。上式由真素数计数和 $2P=T-S$ 得到，未假定全体候选的 Liouville 消去。
2. $e=0$ 可精确求和。$e=1$ 时误差至多 2，若 $3\nmid n$ 可精确求和。相应选择数均严格大于 $\exp(-40)X/(8192 L^4)$。若 $3\mid n$，$e=1$ 误差至多 1 的选择数至多为一。
3. [one_third](source/Quantitative.lean) 给出有实际中央父标签、但 $e=1$ 时没有任何中央父标签达到误差至多 1 的偶数行占全部偶数行的极限 $1/3$。下界见同一文件的 third_lower。这个比例涉及更严的误差要求，不能作为原题的反例。

[ExactFlow.typical_roots](source/ExactFlowRoots.lean) 与 [prime_steps](source/ExactFlowPath.lean) 将上述均匀性输入用于无限递推。对任意固定 $a,b$，充分大时，除了至多 $t/\log^a t$ 个 $4t\le i<5t$ 的根，其余根都可先固定一个非空的保留父标签集。对任意满足宽度限制的掩码和任意目标串，有一个共同模板。任意改写掩码内的位后，每个保留标签都能作无限次四真素数传递，误差至多 2。在非掩码位上使用 [逐前缀匹配](ALIGNMENT.md)。[near](source/IntervalBridge.lean) 的根还可取在任意充分大偶数 $n$ 的 $n/\log^a n$ 邻域。根可以移动，本结论未保证能强制整条预先指定的分支串。

## English guide

The external premise is [IntervalEstimate](source/IntervalEstimate.lean), the required specialization of Theorem 1.1 with $k=3$ and $\varepsilon=1/8$ in the linked preprint. The interval begins just after $Y=J-H-1$ and has length $4H$. Its eighth-power estimate uses the integer cube of the indicator as denominator. The real-character correction is allowed to vary subject to a proved zero and a pointwise envelope. The preprint theorem itself is **not proved in Lean here**.

The checked transfer covers the common sieve cutoff, the integer-to-cyclic identity, the real-zero error, prime powers, fixed-ratio windows and shrinking windows of length comparable to $X/\log^A X$. [FiberGap.consequences](source/IntervalBridge.lean) connects this input to both windows, the two prime-pair Fourier tests, the unweighted and weighted minor-arc conditions, and the one-third limit. [The longer argument](SHORT-BOXES.md) includes a wider paper-level short-box discussion. Its general scale range goes beyond the formal specialization.

Given this premise and fixed natural $a,b$, all sufficiently large $X$ admit at most $DX/\log^b X$ exceptional rows in $[2X,4X]$. Each other even row has at least $X/(8\log^2 X)$ actual central parents. Except for at most a fraction $\log^{-a}X$ of them, both branches and every admissible shift simultaneously satisfy the signed lower bound displayed above at every indicated threshold. Each branch admits more than $\exp(-40)X/(8192\log^4 X)$ four-prime choices within error 2. The error can be zero on branch 0 and on branch 1 when $3\nmid n$. The conditional path theorems permit infinite all-prime continuations with error at most 2 at selected roots, with certain bits freely programmable. The exceptions may still contain an entire prescribed row. Neither universal barycenter preservation nor strong Goldbach follows from these results.
