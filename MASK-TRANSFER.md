# 窗口一致性与双父素数 / From window uniformity to prime parents

`MaskInterval.lean` 和 `MaskWindows.lean` 的最终入口均已严格通过本地 Lean 编译。数学结论是有条件的。

- `Barycenter.ShiftMatrix.interval_prime_rows` 假设 `Barycenter.Transfer.IntervalEstimate`。
- `Barycenter.ShiftMatrix.windows_prime_rows` 假设 `Barycenter.Correlation.PolyWindows`。
- 两个入口都给出 [MASK.md](MASK.md) 的逐行界。十个线性式的版本在 [TEN.md](TEN.md) 中将标签下界提高至 $\rho(n)t/(C\log^2 t)$，并保留这两个入口。

`IntervalEstimate.lean` 给出论文中相关短区间估计所需形式的定义。取 $Y=J-H-1$、$T=4H$，要求 $Y$ 足够大、$Y^{3/4}\le T\le Y$、$2\le z\le\exp((\log Y)^{1/10})$。目标上界是
$$
 \operatorname{integerCube}(\operatorname{raw}(z,w),J,H)
 \le [C(z^{-1/32}+\exp(-(\log Y)^c))]^8
      \operatorname{integerCube}(1,J,H),
$$
其中 $c,C>0$ 固定，$w$ 须满足 `Transfer.correction z w`。精确量词与修正条件以依赖文件为准。`Transfer.poly_from_interval` 把此假设转为窗口假设。归约没有在 Lean 中证明该短区间估计。


## 从窗口一致性到逐行结论 / Window uniformity to rowwise bounds

`MaskWindows.lean` 的终端是 `ShiftMatrix.windows_prime_rows`。它将上述矩阵输入换为 `Barycenter.Correlation.PolyWindows`，并保留相同的逐行结论。`PolyWindows` 本身仍是分析假设。以下归约不要求所有筛级都满足原 `Forecast`，只在存在的配套筛级上使用较弱的误差要求。

### 补全位移

令 $N=128t+1$，$f$ 为实值的 `scaledLift t v`，在 $[2t,16t]$ 上与 $\Delta_v$ 一致。实际自变量 $2n+h-4p$ 位于 $[2t,15t]$。用 $R_{n,n'}(h)$ 表示 `corr` 并以 $f$ 延拓到 $h\in\mathbb Z/N$。取 $S=$ `score`。柯西不等式和平方项非负性给出
$$
 S^2\le 16t^3\sum_{n,n'}\sum_{h\in\mathbb Z/N}|R_{n,n'}(h)|^2.
$$
重要的是先平方再补全。展开内层的 $p,p'$，所有父标签谓词均与 $h$ 无关。置 $x=2n+h-4p$, $u=2(n'-n)$, $w=-4(p'-p)$。此时 $x$ 遍历全群，内层出现
$$
 F(u,w)=\sum_x f(x)f(x+u)f(x+w)f(x+u+w).
$$
固定 $n,p$ 时，$n'\mapsto u$ 与 $p'\mapsto w$ 在原区间上都是单射，因为 $100t<N$。补全非负的 $|F|$ 后应用柯西不等式，
$$
 \sum_{u,w}|F(u,w)|\le N\sqrt{\sum_{u,w}F(u,w)^2}
   = N\sqrt{\operatorname{cube}(f)}.
$$
每个固定 $n,p$ 的代价相同。由 $\#n\le2t$ 与 $\#p\le3t$ 得
$$
 S^2\le96t^5N\sqrt{\operatorname{cube}(f)}.
$$

### 参数与常数

取 $a=A+3$、$d=a+16=A+19$。要求 $0\le\delta$、$\delta(\log t)^d\le 1$、$\operatorname{cube}(f)\le\delta^8N^4$ 已足够。`ShiftMatrix.scalar_score` 甚至允许 $N\le512t$ 且 $\delta(\log t)^d\le3000$，因为
$$
 96\cdot512^3\cdot3000^4\le1024000^4.
$$
于是 $S\le t^2(1024000t/(\log t)^d)^2$。这一步只需误差指数 $d$。宽窗口 `scaledLift_windows` 给出某个固定 $b\ge a$，令 $D=8b+400$，在 `Level (8192*t) v k D` 上给出所需小量。`ShiftMatrix.wide_level` 的构造同时服务于所有 $t\le M\le8192t$，取 $L=\log t$、$v=\lceil L^{2(D+6)+1}\rceil$、$k=\lceil20\log v\rceil$。当 $t\ge8192$ 时 $\log M\le2L$，其余幂次条件由固定指数的对数增长界保证。

`wide_sharp` 提供 `Sharp t b z v`，其中首级 $z$ 由更大的指数 $K(b)=260(2(D+6)+2)+b+16$ 选取。这样 $v^{130}z^{89}\le t$ 且 $\log z\le600\log v$。低层余项
$$
 \operatorname{toler}(t,b)=t^3/L^{b+12}\le t^3/L^{a+12}.
$$
高层位移代价为 $6400\cdot1024000t^3/L^{d-3}$，也不超过 $t^3/L^{a+12}$，因为 $d=a+16$ 且 $L\ge10^{14}$。这解释了放大筛级后仍能保留原来的行密度门槛。`ShiftMatrix.cube_rectangles` 与 `ShiftMatrix.prime_of_rectangles` 完成剩下的推导。

The completion works because the restriction on the parent complement is independent of the shift. After squaring, all shifts can be included with a nonnegative cost. In the completed expansion only the four corners of a parallelogram remain. Their correlation has squared mass equal to the unnormalised third Gowers moment. The selected level works on all scales from $t$ through $8192t$. The exponent controlling the sieve levels may be increased independently of the final density threshold. The resulting theorem still assumes `PolyWindows`, and gives no unconditional resolution of the prescribed-label problem.


## Reproduction

The [entry point](source/MaskInterval.lean) uses explicit hypotheses. See the [build instructions](README.md#reproduction), [recorded log](verified/MaskInterval.log) and [interval input](TRANSFER.md).
