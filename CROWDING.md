# 双点重心的局部集中判据 / A local concentration test for two-point barycentres

[源文件 / Source](source/Crowding.lean) imports [P2Rows](source/P2Rows.lean). All names below are in `Barycenter.Crowding`.

## 中文

**结论边界**　无条件部分证明了缺少表示时必有的局部急跌和粗尺度上界。去掉全部坏行的结论需要额外的局部落差假设。本文没有证明该假设、强哥德巴赫猜想或四真素数原题。

### 区间和落差

令 $I(j,k)=[j,j+2^k)$ 取自然数，`average f j k` 为区间上 $f$ 的算术平均。相邻区间取左或右任一个等长且紧接的自然数区间。若左端不足，只有右邻可用。

* `ceiling f i h C` 要求含 $i$ 的每段长 $2^h$ 区间均值都严格小于 $C$。
* `budget f i h A C` 要求存在非负数 $d_k$，总和 $\sum_{k<h}d_k\le 2(A-C)$。每一级 $k<h$ 只检查含 $i$ 且均值至少 $C$ 的区间。每个这样的区间至少有一侧邻居，使本段均值减去该邻居均值至多为 $d_k$。同一级的全部区间共用该级预算。
* `isolated_drop` 证明，若 $f(i)\ge A$ 且粗尺度上界成立，任取符合总额的预算，必有一级和一段被检查的区间，其每个可用邻居的落差都严格超过本级预算。证明从单点开始，每次选一侧拼接，均值损失至多为该级预算的一半。因而上界和预算条件合起来推出 $f(i)<A$。

### 两个应用

1. 固定 $a\in\mathbb N$，设 $4t\le i<5t$，输入位 $e\in\{0,1\}$，目标偶数 $m=4i+2e$，$L=\log t$。`score t e i` 统计整数区间 $[i-2t,i+2t)$ 中不满足 `probe` 的位置 $p$。`probe` 要求有 $y$ 距 $4p+2e$ 至多 2，且 `tickets t m y` 包含严格超过 $t/(2\cdot10^{12}L^4)$ 个不同的 $q$。若 $m$ 的中央素数对首标签数未超过此界，所有这 $4t$ 个整数位置都失败。区间外的半行计为零。对所有充分大的 $t$，所有满足 $t\le 2^h L^a$ 的 $h$，`coarse` 无条件给出 $C=t$ 的粗尺度上界，`peak` 给出 $A=4t$、总预算 $6t$ 的必要急跌。`fixed_drop` 给出 $h>0$ 时至少一次两侧都严格超过 $6t/h$ 的急跌。

   `near_goldbach` 假设对某个固定的 $a$，每个充分大的偶数都存在一个合适的中心和宽度通过上述预算检验，推出全部充分大的偶数有中央素数对。`exact_goldbach` 使用显式分界 $M$，需要 $4\le m<M$ 的有限验证，以及每个 $m\ge M$ 的粗尺度上界和预算检验。渐近结果没有给出该分界的数值。
2. `load t i` 是 $L^5$ 乘以中央整数位置中未达到 `P2Rows.full t (2*i) p` 的个数，仍只统计 $4t\le i<5t$ 的行。此处检验所有中央整数位置，不要求父位置是素数。`load_coarse`、`load_peak` 以 $A=2t,C=t$ 给出无条件的粗尺度上界和必要急跌。`smooth a t` 要求每个这样的 $i$ 可选一个满足 $t\le 2^h L^a$ 的 $h$ 通过总预算 $2t$ 的检验。

   **条件结论**　假设存在固定的 $a$，对所有充分大的 $t$ 都有 `smooth a t`。`active_all` 给出每行严格多于 $t/(12\cdot10^{12}L^4)$ 个可继承中央真素数标签，删去的标签数至多 $5t/L^5$。每个保留标签与其互补项不同，翻转后仍保留。

   `every_even`、`arbitrary_path` 取每个充分大偶数 $n=2i$，当前尺度 $t=\lfloor i/4\rfloor$。对每个起始保留标签、每条无限二进制输入串和每条自然数指令串，统一策略 `play` 逐步得到 $i'=2i+e$。$j\le6$ 且满足 $m\equiv0\pmod3$ 或 $m\equiv4p+2e+2j-6\pmod3$ 中至少一项时，使用精确目标 $y=4p+2e+2j-6$。其余指令使用距 $4p+2e$ 至多 2 且 $y\equiv m\pmod3$ 的目标。每步有严格超过 $t/(4\cdot10^{12}L^4)$ 个可继续的不同 $q$，下一尺度为 $\lfloor i'/4\rfloor$。对应的 $q,m-q,r$ 是真素数，$q\ne r$，$q+r=y$，$m-r>1$ 且计重素因子数至多二，每个素因子 $\ell$ 满足 $t<\ell^{12}$。`play` 通过经典选择固定一个响应，未给出计算时间上界。

## English

**Scope.** The necessary local drops and the coarse bounds are unconditional. Removing every bad row requires an extra local hypothesis. This module proves neither that hypothesis nor the strong Goldbach conjecture nor the original four-prime statement.

`average f j k` is the mean on the integer interval $[j,j+2^k)$. A neighbour is an immediately adjacent interval of equal length on either side within the naturals. `ceiling f i h C` means that every interval of length $2^h$ containing $i$ has mean strictly below $C$. In `budget f i h A C`, nonnegative allowances satisfy $\sum_{k<h}d_k\le 2(A-C)$. At scale $k<h$, test only intervals containing $i$ with mean at least $C$. Each must have at least one available neighbour whose mean is at most $d_k$ lower. The allowance is common to all tested intervals at that scale. Under the ceiling, `isolated_drop` proves that if $f(i)\ge A$, every such allocation must fail at some tested interval on all available sides. Otherwise appending the better neighbour repeatedly loses at most half the accumulated allowance.

* Write $4t\le i<5t$, $e\in\{0,1\}$, $m=4i+2e$, $L=\log t$. The profiles vanish outside this range of half rows. `score t e i` counts the integers $p\in[i-2t,i+2t)$ for which no $y$ within 2 of $4p+2e$ produces strictly more than $t/(2\cdot10^{12}L^4)$ distinct `tickets` labels $q$. If $m$ has at most that many central prime-pair labels, the score is $4t$. For each fixed natural $a$, all sufficiently large $t$, and every $h$ with $t\le2^hL^a$, `coarse` gives the ceiling $C=t$. Theorems `peak` and `fixed_drop` give necessary drops for a total allowance of $6t$, including a strict drop exceeding $6t/h$ for the constant allocation when $h>0$. `near_goldbach` needs just one successful choice of centre and width per sufficiently large even number with a common exponent $a$. `exact_goldbach` requires an explicit finite base below $M$ plus both the ceiling and the budget at every even number from $M$ onward.
* `load t i` is $L^5$ times the number of central integer positions failing `P2Rows.full t (2*i) p`. It includes composite positions. Theorems `load_coarse` and `load_peak` use $A=2t,C=t$. Assume that for a fixed $a$, `smooth a t` holds for all sufficiently large $t$. This asks every half row in the indicated range to pass the total allowance $2t$ for some width $2^h\ge t/L^a$. Then `active_all` retains strictly more than $t/(12\cdot10^{12} L^4)$ genuine central labels per row, dropping at most $5t/L^5$. Retained labels are distinct from their complements and remain retained under reflection.
* Under this same assumption `every_even` and `arbitrary_path` use $t=\lfloor i/4\rfloor$ for each sufficiently large even $n=2i$. A single classical policy `play` works from every retained label, for every infinite binary input and every sequence of natural instructions. With $i'=2i+e$, a legal instruction $j\le6$ uses exactly $y=4p+2e+2j-6$ when $m\equiv0\pmod3$ or $m\equiv y\pmod3$. All other instructions use a target within 2 of $4p+2e$ congruent to $m$ modulo 3. Each response offers strictly more than $t/(4\cdot10^{12}L^4)$ distinct surviving $q$'s at the next scale $\lfloor i'/4\rfloor$. Here $q,m-q,r$ are prime, $q\ne r$, $q+r=y$, and $m-r>1$ has at most two prime factors counted with multiplicity, each $\ell$ satisfying $t<\ell^{12}$. The policy uses classical choice, with no runtime claim.
