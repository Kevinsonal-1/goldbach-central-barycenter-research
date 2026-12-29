# 十个线性式与双父素数 / A ten-form estimate for prime parents

## 结论与边界

`TenInterval.lean` 中的 `Barycenter.ShiftMatrix.interval_ten_rows` 有显式假设 `Barycenter.Transfer.IntervalEstimate`。其余入口分别是 `windows_ten_rows` 与 `ten_of_forecast`，对应 [MASK-TRANSFER.md](MASK-TRANSFER.md) 和 [MASK.md](MASK.md) 中的窗口一致性与有限矩阵条件。所有结果已在 Lean 中核验相应的蕴含关系。

取任意自然数 $A$。对所有充分大的整数 $t$，存在 $E_t$ 使 $|E_t|(\log t)^A\le t$。每个满足 $35t\le4n\le36t$、$n$ 为偶数且 $n\notin E_t$ 的行都有一个共同偏移 $d=2j-6\in\{-2,0,2\}$。对每个 $e\in\{0,1\}$，存在一组不同的 $p$，满足
$$
 \#D_{n,e} \ge \frac{\rho(n)t}{C_{10}(\log t)^2},
 \qquad \rho(x)=\exp\left(\sum_{\ell\mid x,\ \ell\ \mathrm{prime}}1/\ell\right).
$$
这里 $C_{10}>0$ 是 `ShiftMatrix.Ten.cost`。对每个 $p\in D_{n,e}$，$p$、$n-p$ 都是真素数，且 $n/2<p\le 3n/4$。令 $m=2n+2e$、$y=4p+2e+d$，则 $m<y$ 且至少有
$$
 \frac{W(m)t}{8\cdot10^9(\log t)^4},\qquad W(m)=\max(1,\rho(m)^2/H)
$$
个 $q$ 使 $r=y-q$，$q,m-q,r,m-r$ 互异、均为素数且在 $[m/4,3m/4]$ 内。$H$ 为固定正常数 `RowEight.Boost.allowance`。计数以 $q$ 为序，标签 $p$ 与 $n-p$ 均满足该分支的 `Child`。`Evidence` 还给出 $T-S$ 至少是上述数量下界的两倍。允许两分支的 $D_{n,e}$ 不同，结果没有覆盖任意指定的父标签或排除全部例外行。

## 无条件部分

1. `RowEight.Ten.series_strength` 和 `RowEight.Ten.regular_power` 保留二元哥德巴赫奇异级数 $\mathfrak S(n)$。对偶数 $n\ge2$ 有 $\rho(n)\le \rho(2)\mathfrak S(n)$。除任意对数幂稀疏的行外，二元父标签供给至少与 $\mathfrak S(n)t/(\log t)^2$ 成正比。证明逐素数比较 $n$ 与 2 的欧拉因子，在加权二元平均中把低计数门槛乘以 $\mathfrak S(n)$。
2. `RowEight.Ten.ten_energy` 控制任意 $16t\le m\le20t$、任意固定整数 $a$ 与有限集合 $Y$。令 $n=\max(1,2\lfloor m/4\rfloor)$。若每个 $y\in Y$ 都能写成 $4p+a$，且 $p$、$n-p$ 是大于 $t$ 的真素数，则
$$
 (\log t)^{10}\sum_{y\in Y}\operatorname{count}(m,y)^2
 \le C\,\rho(m)^4\rho(n)t^3.
$$
这里 `RowEight.count` 允许坐标碰撞，足以给互异计数作上界。对每个大素数 $\ell$，四个子标签方向各有 $1$ 或 $2$ 个禁用类，依 $\ell\mid m$ 与否决定。父标签方向补上 $a$ 与 $a+4n$，它们恰在 $\ell\mid n$ 时重合。于是局部总数为 $10-4[\ell\mid m]-[\ell\mid n]$。`TenSampler.lean` 证明附加方向与四个旧方向正交，并在两类重合时只计一次。`TenTest`、`TenSieve` 和 `TenLog` 将其转为截断二阶矩界。
3. `TenSupply.lean` 与 `TenPower.lean` 将父标签供给和上界并入柯西不等式。低计数标签丢弃后，剩余总质量下界同时带有 $W(m)$ 和 $\rho(n)$。平方后用 $\rho(m)^4\le H^2W(m)^2$ 消掉子模数损耗，父标签收益还保留一个 $\rho(n)$。这一步需要相应行的足量真素数计数。推导这些行几乎全覆盖时使用上述分析假设。

## English

For every natural $A$, conditional on `Transfer.IntervalEstimate`, all sufficiently large scales $t$ have at most $t/(\log t)^A$ exceptional rows. For every remaining even $n$ in $35t\le 4n\le36t$, a single displacement in $\{-2,0,2\}$ works in both branches. In each branch separately there are at least $\rho(n)t/(C_{10}\log^2 t)$ distinct central prime parents $p>n/2$ with prime complement. Each such label admits the stated number of ordered, pairwise distinct central prime quadruples. The branchwise sets of labels need not coincide. The analytic premise remains explicit, and the result leaves exceptional rows and prescribed labels open.

The independent ten-form upper bound is unconditional. The two additional linear forms describe the primality of both parents. Their forbidden residue classes coincide precisely at sieving primes dividing the even parent row. Keeping the binary singular series in the supply estimate compensates for that local loss. The nine-form argument of [MASK.md](MASK.md) alone gives a smaller count of distinct parents.


## Reproduction

The [entry point](source/TenInterval.lean) uses explicit hypotheses. See the [build instructions](README.md#reproduction), [recorded log](verified/TenInterval.log) and [interval input](TRANSFER.md).
