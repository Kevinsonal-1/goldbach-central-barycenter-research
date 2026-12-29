# 中央双点重心的七个偏差和短区间例外集

本文讨论[研究台的原始问题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-gn11-central-barycenter)。证明使用短区间素数均匀性定理。全文将有限组合论证、已发表结果、预印本输入和仍待证明的逐点断言分开。

## 1　结论

写 $n=p+s$。在原题中 $p,s$ 均为素数，$n$ 为偶数，$n/4\le p\le3n/4$。下列关于解数的局部结论只用到 $p,s$ 为整数及这个中央条件。取 $e=0,1$，$m=2n+2e$。定义

$$
\mathcal R(m)=\{q<m:q,m-q\text{ 都是素数}\},\qquad
D(m,y)=\{(q,r)\in\mathcal R(m)^2:q\ne r,\ m\le4q\le3m,\ q+r=y\}.
$$

对原题规模的偶数 $m$，标签都是奇数，因此七种可能的和为 $y=4p+2e+2d$，$-3\le d\le3$ 为整数。称一个选择可行，当且仅当

$$
3\mid m\qquad\text{或}\qquad y\equiv m\pmod 3.
\tag{1}
$$

下文的“可行”只代表局部同余条件。等价地，$3\mid n+e$ 或 $p+d\equiv s\pmod3$。Lean 文件用 $j=d+3$ 作自然数下标。

**逐点上界。** 对不满足 (1) 的和，$|D(m,y)|\le1$。非空时必须有 $r=3$ 或 $m-r=3$，并且 $m-3$ 是素数。这里每个目标单独成立，没有例外集。

**局部下界。** 任取 $0<\varepsilon<3/8$ 和 $a>0$。令 $N$ 足够大，取整数 $H,Z$ 满足

$$
N^{5/8+\varepsilon}\le H\le N/64,\qquad 4\le Z,\qquad Z+H\le N/8 .
$$

令 $P,S$ 为任意非负整数。在 $P\le p<P+H,\ S\le s<S+H$ 的方框中，只考察 $N\le p+s\le 2N$ 且 $p$ 在中央的点。除至多 $O_{\varepsilon,a}(H^2/\log^a N)$ 个点以外，两个 $e$ 和全部七个 $d$ 同时有下列结论。只要 (1) 成立，就有

$$
|D(m,4p+2e+2d)|\ \ge\ \kappa\,H/\log^4 N,\qquad
\kappa=\exp(-40)/128.
\tag{2}
$$

这些解的两个首项为 $A+x,A-x$ 的适当排列，其中 $A=2p+e+d$，$Z\le x<Z+H$。特别地，可令 $Z=4$，从而两个位置与 $2p+e$ 都相距至多 $H+6$。隐常数与方框的位置及 $Z$ 无关。每次指定一个方框和一个 $Z$ 后确定例外集。没有把所有 $Z$ 的例外集取并。证明用到了 Siegel 定理，起始点不具有效性。

**原题的典型最优误差。** 对任意固定 $a>0$，在 $[2X,4X]$ 上，除 $O_a(X/\log^a X)$ 个偶数外，每个偶数都有至少 $X/(8\log^2 X)$ 个实际的中央素数父项。每个这样的偶数除至多 $1/\log^a X$ 比例的父项外，都满足下表。其中“许多”指至少有某个绝对正常数乘 $X/\log^4 X$ 组不同的有序解。

| 行的条件 | $e=0$ | $e=1$ |
| --- | --- | --- |
| $3\nmid n$ | 精确相等有许多解 | 精确相等有许多解 |
| $3\mid n$ | 精确相等有许多解 | 误差 2 有许多解，精确相等至多一解 |

为使误差至多 1 时连一解都没有，对 $3\mid n$ 的行还需排除 $2n-1$ 为素数的情形。去掉至多 $O(X/\log X)$ 行后，表中第二行保留的父项的最小误差就是 2。因而区间里**有实际中央父项且 $e=1$ 时每个中央父项都无法做到误差 1** 的偶数占全部偶数的比例趋于 $1/3$。这个比例的下限由独立的 Lean 证明给出，不需引入短区间预印本。

## 2　逐点的模 3 分析

若 $3\nmid m$，一组素数分拆中两项均大于 3 时，两项必须同余于 $-m\bmod 3$。中央条件保证 $q,m-q>3$。若 $r,m-r>3$，则 $q+r\equiv-2m\equiv m\bmod3$。不满足 (1) 时，只剩 $r=3$ 或 $r=m-3$，且另一项必须为素数。对固定 $y$，每个 $r$ 唯一决定 $q$。两种 $r$ 相差 $m-6>m/2$，两个相应的 $q$ 不能同时在中央区间。此处只需 $m\ge20$。

写 $B=2s+e-d$，于是 $m=A+B$，$y=2A$。条件 (1) 等价于 $A,B$ 同为 3 的倍数或都不是 3 的倍数。它也恰好刻画了四个数 $A\pm x,B\pm x$ 的模 3 共同筛选何时有剩余。因 $A,B$ 同奇偶，模 2 总有一个余数可用。对 $\ell\ge5$ 的素数，至多四个禁余数。这些同余条件本身并不保证每个目标有共同素数解。

对原题实际父项，$p,s>3$。若 $e=0,d=0$，条件 (1) 总成立。若 $e=1,d=0$，(1) 当且仅当 $3\nmid n$。若 $e=1,3\mid n$，取 $d=1$ 或 $d=-1$ 使 $p+d\equiv s\bmod3$ 即可。

## 3　短区间的外部输入

令 $L=\log N$，先任选一个需要的精度 $R>0$。取足够大的固定 $B_0>32(R+3)$、$w=L^{B_0}$，定义

$$
P_w=\prod_{\ell\le w}\ell,\qquad C_w=\prod_{\ell\le w}(1-1/\ell)^{-1},\qquad
\Lambda_w(t)=C_w\,1_{(t,P_w)=1}.
$$

以上乘积只遍历素数。对 $Y\asymp N$、$Y^{5/8+\varepsilon/2}\le T\le Y$，使用 Joni Teräväinen 的预印本 [Quantitative Gowers uniformity of the primes in intervals of length $X^{5/8+\varepsilon}$，版本 2，定理 1.1，第 2 页](https://arxiv.org/pdf/2610.03707v2#page=2)，取 $k=3$。$w\le\exp((\log Y)^{1/10})$ 对充分大的 $N$ 成立，且 $a_3=1/32$。这个定理给出的比较对象包含可能的 Siegel 零点修正。

若存在该修正，其模数 $q\le w$。Siegel 定理的实零点形式给出任意固定 $\eta>0$ 下 $1-\beta\gg_\eta q^{-\eta}$。取 $\eta=1/(2B_0)$，得到 $t^{\beta-1}\le\exp(-c_{B_0}\sqrt{\log N})$。另一方面 $C_w=O(\log w)$ 可用 Mertens 乘积定理，甚至更粗的 $C_w\le (1+\log w)^{2\exp(1)}$ 就够。后一界由 $s_0=1+1/\log w$、$\sum_{\ell\le w}1/\ell\le\exp(1)\log\zeta(s_0)$ 及 $\zeta(s_0)\le 1+\log w$ 得到。故 $C_w\le L$ 对充分大的 $N$ 成立。修正项的上确界比任意固定负对数幂更小。由三角不等式及文章的区间范数定义，

$$
\|\Lambda-\Lambda_w\|_{U^3((Y,Y+T])}\ll_{\varepsilon,R} L^{-R}.
\tag{3}
$$

这里使用的是正规化区间范数。对实函数，将其零延拓到整数，八次方分子是八顶点乘积对基点与三个增量的求和，分母是区间指示函数的相同求和。分母至多 $T^4$，因为基点与三个相邻顶点就决定了其余四个顶点。

## 4　有限群上的四项比较

取奇数 $M=16H+1$，$G=\mathbb Z/M\mathbb Z$。写 $\Delta_u f(z)=f(z)f(z+u)$，实函数的三阶 Gowers 范数按

$$
M^4\|f\|_{U^3(G)}^8=\sum_{u,v,z,t\in G}\Delta_u\Delta_v f(z)\,\Delta_u\Delta_v f(z+t)
$$

定义。若绝对值分别至多 $P_0,Q_0,R_0$ 的三个权函数为 $g,j,k$，则

$$
\left|\sum_{a,x\in G}j(a)k(x)g(a-x)f(a+x)\right|
 \le M^2 P_0Q_0R_0\|f\|_{U^3(G)}.
\tag{4}
$$

先对 $x$ 用 Cauchy–Schwarz 消去 $k$，成对的 $a$ 写为 $a,a+u$。再对 $(u,a)$ 用 Cauchy–Schwarz 消去 $j(a)j(a+u)$，成对的 $x$ 写为 $x,x+v$。令 $d=a-x$，此时四个 $g$ 的乘积只含 $u,v,d$。最后对 $(u,v,d)$ 用同一个不等式。余下的 $f$ 的四顶点乘积在基点 $d+2x$ 上取和。倍乘 2 是 $G$ 上的置换，因而最后结果恰为上述八顶点和的倍数。展开的三个步骤分别在 FirstCS、SecondCS、PairBound 中核验。

对四个函数 $f_i$ 及 $|k|\le1$ 定义

$$
T_f(a,b)=\sum_{x\in G} k(x)
 f_1(a+x) f_2(a-x) f_3(b+x) f_4(b-x).
$$

若 $f_i,g_i$ 的绝对值都至多 $U$，且 $\|f_i-g_i\|_{U^3(G)}\le\delta$，则

$$
\sum_{a,b\in G}|T_f(a,b)-T_g(a,b)|\le 4\delta U^3 M^3.
\tag{5}
$$

乘以逐点选择的符号 $S(a,b)$ 后逐项替换。替换第一项时，固定 $b$，把 $S(a,b)$ 看作 $j(a)$，把后两项的乘积并入 $k(x)$。使用 (4) 得到 $M^2\delta U^3$。第二项把 $x$ 换成 $-x$，第三和第四项把 $a,b$ 对调。这证明了 (5)，见合并模块的 discrepancy。此处可取任何依赖两个中心的有界选择函数，故能处理按解数大小挑出的例外集。

## 5　嵌入短区间

固定 $e,d$ 和非空待查方框，令 $A_0=2P+e+d,\ B_1=2S+e-d$。用 $a=2(p-P)$、$b=2(s-S)$ 和 $t=x-Z$。这些参数在 $G$ 中的表示没有冲突。对四个基数

$$
J=A_0+Z,\quad A_0-Z,\quad B_1+Z,\quad B_1-Z
$$

分别定义 $f_J(z)=\Lambda(J-H+[z+H]_M)$，只在最小非负余数 $[z+H]_M<4H$ 时采用此值，其他位置填零。$g_J$ 把 $\Lambda$ 改为 $\Lambda_w$。在 (5) 中使用 $k=1_{[0,H)}$，四个参数 $a\pm t,b\pm t$ 各自在 $[-H,3H)$ 内。故 $T_f(a,b)$ 恰是区间内 $\Lambda(A+x)\Lambda(A-x)\Lambda(B+x)\Lambda(B-x)$ 的和。

非空条件保证 $P,S\ge N/4-H$ 且 $P,S\le 3N/2$。对充分大的 $N$，四个 $Y=J-H-1$ 都在 $[N/4,4N]$，且 $Y^{5/8+\varepsilon/2}\le4H\le Y$。于是 (3) 可用于这四个长度为 $4H$ 的区间。一个八顶点立方体若所有顶点都在长度 $4H$ 的支撑内，把区间平移到 $[0,4H)$ 后，每个面的交错和绝对值都小于 $8H<M$。这些交错和在模 $M$ 意义下为零，所以作为整数也等于零。基点和三条边就唯一确定了整数立方体。反向投影也成立。

由此，有限群的八次方未归一化和与整数区间里的八次方分子相等，故 $\|f_J-g_J\|_{U^3(G)}\ll_{\varepsilon,R} L^{-R}$。取 $U=2L$，由 (5) 得

$$
\sum_{p,s}|T_f(2(p-P),2(s-S))-T_g(2(p-P),2(s-S))|
 \ll_{\varepsilon,R} H^3 L^{3-R}.
\tag{6}
$$

## 6　逐个可行目标的模型下界

令 $\nu_\ell$ 为 $\{A,-A,B,-B\}$ 模 $\ell$ 的不同余数个数。若满足 (1)，则 $\nu_\ell<\ell$ 对每个素数成立，且 $\nu_\ell\le4$。模型权之和满足一致公式

$$
T_g(a,b)=H\prod_{\ell\le w}\frac{1-\nu_\ell/\ell}{(1-1/\ell)^4}+o(H).
\tag{7}
$$

这里 $w$ 随 $N$ 增长，不能直接把一个超长周期的完整平均代入短区间。用截断容斥可证明 (7)。对每个 $\ell\le w$ 设一个事件，表示 $x$ 命中其禁余数。对不同素数组成的集合 $D$，中国剩余定理给出同时命中的整数个数

$$
H\prod_{\ell\in D}\nu_\ell/\ell+O\!\left(\prod_{\ell\in D}\nu_\ell\right).
$$

取 $r=\lceil(\log\log N)^2\rceil$，用 Bonferroni 的两侧不等式截到 $2r,2r+1$ 阶。所有区间取整误差合计至多 $\sum_{j\le2r+1}(4w)^j=N^{o(1)}$。主项的归一化绝对尾和至多

$$
\sum_{j>2r}\frac{(4\sum_{\ell\le w}1/\ell)^j}{j!}.
$$

括号内至多 $O_{B_0}(\log\log N)$，而 $r$ 为其尺度的平方。由阶乘下界，尾和小于任意指定的负对数幂。乘上 $C_w^4\le L^4$ 不改变 $o(H)$ 结论。

每个局部因子都至少为 $(1+40/\ell^2)^{-1}$，这是 [small_prime](source/Quantitative.lean) 中的初等不等式。对所有素数取积至少为 $\exp(-40)$，因为 $\sum_{n\ge2}1/n^2\le1$。因此对充分大的 $N$，可行目标的模型和至少是 $\exp(-40)H/2$。

## 7　回到未加权素数和原始父项

固定 $e,d$ 后，可行点若 $T_f(a,b)<\exp(-40)H/4$，就使 (6) 左端至少多出 $\exp(-40)H/4$。选 $R>a+4$，这种点至多 $O_{\varepsilon,a}(H^2/L^a)$ 个。四个形式中任一项为非素数的素数幂时，整个乘积至多 $(2L)^4$。每个形式对 $x$ 都是单射，在 $[1,5N]$ 内的高次素数幂只有 $O(\sqrt N\log N)$ 个。因此这些项的总权重逐点至多 $O(\sqrt N\log^5 N)=o(H)$。删掉它们后，至少还剩 $\exp(-40)H/8$ 的权重。每一个剩余解权重至多 $16L^4$，从而得到 (2) 的常数。

若 $p\le s$，取 $q=A+x,r=A-x$。有 $m/4-3\le A\le m/2+3$，故 $m/4\le q\le3m/4$。若 $p>s$，交换两个首项，由 $m/2-3\le A\le3m/4+3$ 同样得到中央条件。所有四项均大于 3，$q\ne r$，而 $m-q,m-r$ 是 $B-x,B+x$ 的适当排列。不同的 $x$ 对应不同有序对。最后把两种 $e$ 和七种 $d$ 的例外集合并即可。

这里尤其要注意，(6) 衡量的对象涵盖所有整数对，尚未施加父项的素性。把坏点限制在实际父项上只会减少计数。为了把坏点比例换成按行和按实际父项的比例，取 $N=2X$，$H=\lfloor N/128\rfloor$，$Z=4$，用有界多个方框覆盖全部待查点。变换 $(n,p)\mapsto (p,n-p)$ 为单射，故任意固定 $b>0$ 下，实际坏父项总数为 $O_b(X^2/\log^b X)$。

先前的 [many_parents](source/Quantitative.lean) 及 [rare](source/Quantitative.lean) 已经给出任意固定幂次的稀少行估计。去掉 $O_a(X/\log^a X)$ 行后，行内父项数至少为 $X/(8\log^2 X)$。若一行有超过 $1/\log^a X$ 比例的坏父项，这一行至少贡献 $X/(8\log^{a+2}X)$ 个坏点。上一段取 $b=2a+3$ 即得第 1 节的逐行结论。

区间内共有 $X+1$ 个偶数，其中 $X/3+O(1)$ 个能被 3 整除。对于后者，$2n-1$ 为素数只涉及 $O(X/\log X)$ 行，可由 Chebyshev 的 $\vartheta$ 上界及 $n\mapsto2n-1$ 的单射性直接得出。对不被 3 整除的偶数，除上述稀少行外，许多实际父项在 $e=1$ 时达到精确相等。因此有实际父项而全部无法达到误差 1 的行数为 $X/3+O(X/\log X)$。

## 8　与 Lean 证明逐项对应

[合并证明](source/Quantitative.lean) 采用等价但更便于核查的顺序。先把 $\Lambda$ 换成只在素数上取值的 $\theta(t)=1_{\mathbb P}(t)\log t$。由第 7 节的计数，$[1,5N]$ 内非素数的素数幂有 $O(\sqrt N\log N)$ 个。将 $\Lambda-\theta$ 限制到第 5 节的区间并零延拓到 $G$，八顶点乘积非零时，第一个顶点至多有 $O(\sqrt N\log N)$ 种选择，三条边至多有 $M^3$ 种选择。每项绝对值至多 $(2\log N)^8$，故归一化三阶范数的八次方为 $O(\sqrt N\log^9 N/H)$。它小于任意固定的负对数幂。由范数的三角不等式，第 5 节对 $\Lambda$ 的估计同样适用于 $\theta$。筛界取 $z=\lfloor w\rfloor$，对充分大的 $N$ 有 $z^{82}\le H$，第 6 节的下界也可直接由 [rough_score](source/Quantitative.lean) 得到。

[Input](source/Quantitative.lean) 要求 $C_z\le U$、$5N\le \exp U$、$\delta\ge0$，并对每个满足 $N\le4(J-H-1)$、$J\le4N$ 的整数 $J$ 给出零延拓比较的三阶范数上界 $\delta$。取 $U=2\log N$ 及任意指定负对数幂的 $\delta$。这一范围满足第 3 节的尺度要求。[short_boxes](source/Quantitative.lean) 给出的例外数上界为 $14\cdot80000\exp(40)\delta U^3H^2$。若同余可行并且不在例外集内，指定短区间的解数 $c$ 满足 $4cU^4>\exp(-40)H$，这还允许将 (2) 的分母从 128 减至 64。

[DyadicUniformity](source/Quantitative.lean) 仅需 $N=2X,H=\lfloor X/64\rfloor$，取 $U=2\log X$。对任何 $r\in\mathbb N$ 和充分大的 $X$，第 3 至 5 节连同上段给出 $\delta(\log X)^r\le1$，可在引用外部估计时多取一次对数幂来吸收常数。[quantitative_rows](source/Quantitative.lean) 允许排除的行数和每行排除的父项比例分别指定两个幂次。保留的每个目标至少有 $\exp(-40)X/(8192\log^4 X)$ 组解。[obstruction_error 和 one_third](source/Quantitative.lean) 则给出前述三分之一比例的误差项与极限。

上述按比例窗口的 Lean 推论保留显式假设。对 $H=\lfloor X/64\rfloor$ 及指定的一族对数尺度，后续证明已将实零点、素数幂和区间嵌入处理归入 [TRANSFER](TRANSFER.md)。预印本的均匀性定理仍依赖文献。本笔记中任意短尺度和位置的更广结论按纸面论证阅读。合并文件的公理列表不会显示作为定理参数传入的数学假设，核验时需同时查看定理陈述。

## 9　对原题的限制

上述结果没有给出任意一个指定父项的四素数解。即使能把坏点上界写成任意负对数幂乘方框面积，对固定的幂次，这个上界仍会随尺度增大。三次 Cauchy–Schwarz 需要对一个方向作平均。若同时固定 $p,s$，这个方向就消失。原题要求在该点找到一个解，这正是尚未处理的量词。

[第 3 节引用的预印本](https://arxiv.org/abs/2610.03707v2) 提供算术输入。形式化范围及文献依赖见[接口说明](TRANSFER.md)。本文不主张这些结论已完成整套 Lean 形式化，也不主张文献优先权。
