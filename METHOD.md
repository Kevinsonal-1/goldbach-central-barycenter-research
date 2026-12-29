# 陈氏换筛和最后的正余量

本页解释 [P2Certified.lean](source/P2Certified.lean) 使用的 3+P₂ 证明。严格证明和数值证书都在 Lean 源码中。这里的 $t$ 是算术尺度，$N$ 是 [ChenSelect](source/ChenSelect.lean) 选出的辅助整数，不能和原命题中的父行 $n$ 混同。

## 1. 缩到两个筛选区间

设 $m=2n+2e$，$y=4p+2e+2j-6$。固定 $q$ 后其余三个位置是 $m-q$、$r=y-q$、$s=m-y+q$。目标格满足 $16t\le m\le20t$ 和 $m-12\le2y\le3m+12$。根据 $y\le m$ 或 $m\le y$ 选取起始点为 $6t$ 或 $11t$ 的区间。只要这两个区间上的坏格数得到控制，就能通过每个固定 $(e,j)$ 的单射拉回到 $(n,p)$。十四个原像取并，额外消耗一个对数幂即可恢复任意指定的指数。模 3 筛选是局部可解条件，不能把所有七个偏差无条件算入。

## 2. 识别会得到正分的合数

取 $N^{2998}\le t$，$20t<N^{3000}$，$z=N^{270}$，$w=V=N^{1000}$，$E=N^{1497}$，$R=N^{1498}$。要求第四项 $s$ 没有不超过 $z$ 的素因子。考察分值 $2-\#\{\ell\text{ 为素数}:z<\ell\le w,\ \ell\mid s\}$。

[ChenSwitch.detect](source/ChenSwitch.lean) 证明，若 $s<w^3$ 有三个或更多素因子且未被初筛去掉，则至少发生以下情形之一。

1. 某个 $z<\ell\le w$ 满足 $\ell^2\mid s$，这类行按平方倍数估计。
2. 至少两个不同的区间素因子整除 $s$，这时分值非正。
3. $s=p_1p_2p_3$ 且 $z<p_1\le w<p_2\le p_3$。这种正分需要单独扣除。

对第三种情况，把 $q,r$ 两个真实素数权保留，利用 $s$ 的三因子分解，改对 $m-q$ 使用上筛。[ChenFourier](source/ChenFourier.lean) 控制换位后的傅里叶误差。[ChenLocal.relative_board](source/ChenLocal.lean) 将换位主项与原主项比较，同时保留两个误差项。对角线 $q=r$ 单独扣除。没有假定第四项的刘维尔符号消去。

## 3. 分布估计与数值闭合

[FourthThree](source/FourthThree.lean) 的 `Barycenter.Frequencies.Grid.input3` 由有限有理频率展开和带权二阶矩证明。选择参数保证所需的近平方根水平。所依赖的 [FourthCross](source/FourthCross.lean) 及 [ThirdTransfer](source/ThirdTransfer.lean) 一起列在依赖图中。原来带有 `Five.Input3` 和 `Chen.Signal` 显式前提的定理在这里被实例化为无附加数论假设的命题。

[ChenSieve](source/ChenSieve.lean) 用有限筛递推，取 $d=2.08$、$k=1.55$、$T=d+1$、$K=T+1/k$。令下筛误差 $D(s)=\min(1,e^{k(d-s)})$，上筛误差在 $s\le T$ 时为 $K/s-1$，在 $s>T$ 时为 $e^{k(T-s)}/(kT)$。[ChenNumeric](source/ChenNumeric.lean) 把素数分成 $(N^i,N^{i+1}]$，$270\le i<1000$，以 Mertens 第一定理的显式上界及指数函数的有理下界逐段向上取整。

| 量 | 独立核算的整数和，单位为 10⁻⁷ | 证明使用的上界 |
| --- | ---: | ---: |
| 单素数扣分 | 15904339 | 1.591 |
| 三因子换位消耗 | 5737033 | 0.575 |

[ChenSignal](source/ChenSignal.lean) 用 Mertens 第三定理控制相对筛密度。参数为 $\sigma=5.54$、$\rho=1.496$，密度比不超过 $0.2701$。扣除直接损失后得分至少 $2(1-0.005)-1.591=0.399$。继续扣除换位项后，保守下界是

$$
0.399-0.575\cdot 1.002\cdot0.2701\cdot\frac{K}{1.496}
=\frac{2666220399}{231880000000}>0.01.
$$

[recount.py](recount.py) 以另一种有理数表达重算两个整数和及上述余量，输出见 [recount.log](recount.log)。该脚本不承担任何未核验的数学假设。Lean 另行证明从实际素数和到整数证书的上界。

## 4. 从正余量到共同例外与多解

[ChenBoard2](source/ChenBoard2.lean) 将余量与分布误差、平方倍数、对角损失合并；[ChenSelect](source/ChenSelect.lean) 选参并处理两个分支。这里对整个格集合估计，允许坏格任意集中。用 [AbundantTwo](source/AbundantTwo.lean) 把可删除的少量标签计入损失，得到 $t/(2\cdot10^{12}\log^4t)$ 的逐格下界，详见 [数量说明](ABUNDANCE.md)。

[P2Eighth](source/P2Eighth.lean) 使用不同的分段线性筛函数和 $z=N^{375}$，把存在性版本的素因子下限提高到 $(20t)^{1/8}$ 以上。这个变化未消除半素数。第四项仍可能是两个很大的素数相乘。

## English proof map

The argument estimates failures in two-dimensional sets of targets. Three genuine prime weights are retained. After removing small divisors of the fourth entry, a positive weight with at least three prime factors is explained by a repeated factor or a structured triple product. Switching the sieve to the complementary prime slot controls that triple product. The finite Fourier estimates and the relative local-density comparison are separate theorems. The resulting margin exceeds one percent in the normalized inequality. Higher logarithmic powers absorb the union over the fourteen branch and shift pairs. Keeping a budget for surviving labels yields the multiplicity statement. This does not settle primality of the fourth entry or remove all exceptions.
