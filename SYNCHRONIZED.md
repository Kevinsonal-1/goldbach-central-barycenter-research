# 分散的起始行共用位串 / One template for separated starting rows

[SharedState](source/SharedState.lean) 与 [SharedForest](source/SharedForest.lean) 使用 [Alignment](source/Alignment.lean) 中的允许量和逐位选择规则。以下参数均为预先固定的自然数。

1. 当 $t$ 充分大时，选出 $G\subseteq[4t,5t)$，排除至多 $t/\log^a t$ 个半行。半行 $i$ 代表偶数 $2i$。
2. 任取非空 $X\subseteq G$，满足 $|X|\le\log^c t$。各行无需相邻。选任意掩码 $M$ 和二进制目标 $E$。要求所有 $k$ 均有 $2^{|M\cap[0,k)|}\le\log^b(2^k t)$。
3. 选出一条共同的二进制模板。任意在 $M$ 之外遵守模板的串 $\sigma$，同时适用于全部 $i\in X$。对每个前缀，若掩码外有 $g$ 位，其中 $h$ 位与目标相符，则 $2h+1>g+\sqrt g$。

**无条件**的 same_routes 另固定 $v,u,d$。每一行都满足 [reliable](source/ForestRoots.lean)，可以在规定范围内修改块和变动起点，再选择 [两种模式](source/PrimeSwitch.lean)。三素数加 P₂ 时误差至多 2。四素数模式允许误差随尺度增长。

**有条件**的 same_primes 使用 [IntervalEstimate](TRANSFER.md)，对未修改的共同串得到 [unbroken 与 prime_steps](source/ExactFlowPath.lean)。从保留标签出发，每步有四个真素数、误差至多 2。当前偶数不是 3 的倍数或位为零时可取误差零。两个定理允许选择不同的 $G$ 和模板。

## English

First remove at most $t/\log^a t$ of the half-rows in $[4t,5t)$. Any nonempty set of at most $\log^c t$ survivors may now be specified, with no proximity requirement. Next choose a mask satisfying the bound above and any target. One template then works for every selected root, for every assignment of the masked bits. The prefix accuracy bound concerns only unmasked digits. The two-mode conclusion is unconditional. The four-prime conclusion with error at most two assumes the external interval estimate. Both conclusions concern retained starting labels. They allow different exceptional sets. They imply neither disjoint outputs nor success for every prescribed infinite string.

The proof starts with the sum of the individual potential bounds. Each masked step doubles the number of current nodes, and the other steps preserve it. The exact size at depth $k$ is $|X|$ times the mask width. Charging at exponent $b+c+3$ pays for both factors and the prefix accuracy allowance. This is why the roots can be selected together after the exceptional set has been fixed.
