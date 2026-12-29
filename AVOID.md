# 3+P₂ 中的额外素因子避让与同时选择

命名空间为 `Barycenter.AvoidTwo`。本目录只处理已有候选的删选与组合，不增加原定理覆盖的父标签。数学输入是同题的 Chen 换筛与格点估计，已在 [AbundantTwo](source/AbundantTwo.lean) 合并。这里的 P₂ 表示大于 1、按重数至多含两个素因子的整数。

## 中文说明

取充分大的整数 $t$，$8t\le n<10t$，$n\le4p\le3n$，$e\in\{0,1\}$，$m=2n+2e$。设 $j\in\{0,\ldots,6\}$，$y=4p+2e+2j-6$。合法条件为 $3\mid m$ 或 $m\equiv y\pmod 3$。候选 $q$ 确定 $r=y-q$。其中 $q,m-q,r$ 为素数，$m-r$ 为 P₂，任一素因子 $\ell$ 均满足 $t<\ell^{12}$，且 $q\ne r$，$m\le4q\le3m$。

* [AvoidTwo.lean](source/AvoidTwo.lean) 中对每个禁用素数 $\ell$，前三个真素数中任一项被其整除就等于 $\ell$，故最多损失三个 $q$。若 $\ell^{12}\le t$，第四项没有额外损失。否则用商 $(m-r)/\ell$ 将第四项的冲突标签单射到 $\{1,\ldots,\lfloor m/\ell\rfloor\}$。这些计数对任意候选子集 $U$ 仍成立。
* [AvoidBudget.lean](source/AvoidBudget.lean) 允许在看到 $m,y,U$ 后指定素数集 $S$。若 $m\le20t$，$L>0$ 且 $[256(\#S+1)L]^{12}\le t$，删除所有四项中至少一项与 $S$ 中某素数不互素的标签后，删除量 $D$ 满足 $(D+1)L\le t/8$。特别地，$\#U\cdot L\ge t$ 蕴含保留量 $H$ 满足 $8H\ge7\#U+8$。对任意常数 $C>0$ 和固定自然数 $A$，若 $L=C\log^A t$，则充分大时 $(\#S)^{13}\le t$ 足以满足上述条件。
* [AvoidAbundant.lean](source/AvoidAbundant.lean) 取 $L=2\cdot10^{12}\log^4t$，对所有允许的 $(e,j)$ 以及上述任意 $S$，都有 $7t<16\cdot10^{12}H\log^4t$。同一个例外集是 $E_t=$ `AbundantTwo.excluded t`，对任一固定自然数 $A$，充分大时 $\#E_t\log^A t\le\min(t^2,\#\mathrm{actual}(t))$。这里 $\mathrm{actual}(t)$ 是范围内的偶数 $n$ 与中央素数分拆标签 $p$ 组成的全体有序对。`near` 还保证对每个 $e$ 可以先固定一个偏差至多 2 的 $y$，再对所有容许 $S$ 同时给出上述界。
* [GreedyTwo.lean](source/GreedyTwo.lean) 仅依赖 Mathlib。对有限族 $I$，若每个合格候选的素因子支撑集至多含 5 个素数，且每个指标都能避开任一大小至多 $5\#I$ 的素数集，则可为全部指标同时选出合格候选，使支撑集两两不交。归纳时避开已选支撑的并。重复版按 $0\le a<k_i$ 展开指标，预算改为 $5\sum_i k_i$。支撑不交不单独保证同一个候选内部各项互素。

## English summary

For a fixed target $q+r=y$, three entries $q,m-q,r$ are primes and the fourth, $m-r$, has at most two prime factors counted with multiplicity. Every prime divisor of the fourth entry satisfies $\ell^{12}>t$. Each forbidden prime $\ell$ rules out at most three labels through the prime entries, plus at most $\lfloor m/\ell\rfloor$ through the fourth entry if $\ell^{12}>t$. The last bound follows by injecting the affected labels into the positive quotients $(m-r)/\ell$.

For any subset $U$ of candidate labels, $m\le20t$, $L>0$, and $[256(\#S+1)L]^{12}\le t$, removing labels whose entries have a divisor in the prime set $S$ costs at most $t/(8L)-1$ labels. Thus if $\#U\cdot L\ge t$ at least seven eighths of the candidates survive. With $L=2\cdot10^{12}\log^4t$, every set with $(\#S)^{13}\le t$ is covered for sufficiently large $t$. The set $S$ may depend on the target. The same exceptional parent set from AbundantTwo suffices for all admissible shifts, and one can choose a target with error at most 2 before choosing $S$. The proof retains the possibility of a composite fourth entry and the original exceptional set.

The independent greedy lemma selects pairwise disjoint prime supports across finite families. At each step the forbidden set is the union of earlier supports. Repetitions are handled by replacing each index $i$ with $k_i$ copies. Internal coprimality of a single candidate requires a separate argument.
