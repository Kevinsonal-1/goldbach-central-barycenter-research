# 精确首步的无重叠分配 / Disjoint exact first steps

[DisjointReplies.lean](source/DisjointReplies.lean) imports [MovingWindows.lean](source/MovingWindows.lean). All new declarations live in `Barycenter.Replies`.

## 中文

固定自然数 \(a,b,v,B,C,D\)，记 \(L=\log t\)。`simultaneous_dispatch` 证明，对充分大 \(t\)，存在素数集合 \(Q\subset(16t,17t]\)，其余素数所占比例至多 \(L^{-a}\)。选定 \(Q\) 后，可以任取

- \(P\subseteq Q,\ |P|\le L^{a+2b+8}\)。
- 两个有限自然数集 \(F,G\)，满足 \(2^{23}L^8(2|F|+|G|)\le t\)。它们分别禁用首步输出值和正距离。

一次分配同时处理每个 \(p\in P\)、每个整数 \(1\le d\le L^b\)、左右两侧、每个所选搭档 \(s\) 及两个分支 \(e=0,1\)。每侧可选
\[
K=\left\lfloor\frac{t}{2^{27}L^{a+3b+16}}\right\rfloor
 \ \ge\ \frac{t}{2^{28}L^{a+3b+16}}
\]
个不同素数 \(s\in(16t,17t]\)，满足 \(s\equiv p\bmod d\)、\(0<|s-p|<t/L^{b+1}\)。同侧具体名单可依赖 \(p,d\) 和侧别，两个分支共用名单。各请求的距离 \(x>0\) 全局互异且均避开 \(G\)。四个输出
\[
2p+e+x,\quad 2p+e-x,\quad 2s+e-x,\quad 2s+e+x
\]
全为真素数，集合内部及不同请求之间均无重数，且均避开 \(F\)。`scheduled_card`、`quartet_prime` 给出并集基数和可延续标签。原行 \(n=p+s\)，下一行 \(m=2(n+e)\)，前两数之和恰为 \(4p+2e\)。`all_intervals` 表明选好名单后，对包含 \(p\) 且 \(hL^b\ge t\) 的任意闭区间 \([u,u+h]\)，至少一侧整份名单落在该区间内。

分别按每个 \(n\) 继承 `IntervalLaunch.joint` 的可编程路径保证。这里的精确性与全局无重数均指本次首步。未声称任意指定原行都能如此起步，未要求所有搭档都在 \(Q\)，也未声称后续每步都能精确四真。

一般引理 `schedule` 允许任意有限指标族，包括相同父对与分支的多次请求。每个请求需具备 `PartnerCore.nearby`。若 \(2^{21}L^8(2|F|+|G|+9|I|)\le t\)，可完成同样的无重叠分配。一个禁用输出至多排除其到两个中心的两个距离。每完成一次请求新增四个禁用输出和一个禁用距离，代价至多九。

## English

Fix nonnegative integer parameters \(a,b,v,B,C,D\) and put \(L=\log t\). For sufficiently large \(t\), `simultaneous_dispatch` retains a set \(Q\) of primes in \((16t,17t]\), discarding at most a fraction \(L^{-a}\). After fixing \(Q\), choose any \(P\subseteq Q\) with \(|P|\le L^{a+2b+8}\) and any finite forbidden value and distance sets \(F,G\) with \(2^{23}L^8(2|F|+|G|)\le t\).

One assignment handles every \(p\in P\), each integer \(1\le d\le L^b\), both sides, all chosen partners \(s\), and both bits \(e=0,1\). Each side gets the \(K\) distinct partners quantified above in \((16t,17t]\), congruent to \(p\bmod d\), with \(0<|s-p|<t/L^{b+1}\). The two branches share the same list. All chosen positive distances are distinct and avoid \(G\). The four displayed outputs are genuine primes, pairwise disjoint within and across all requests and avoiding \(F\). Their first two sum to \(4p+2e\), and their complementary row is \(2(p+s+e)\). The lemmas `scheduled_card` and `quartet_prime` certify the union size and retained labels. After the assignment is fixed, every closed interval of length \(h\ge t/L^b\) containing \(p\) contains an entire list from at least one side by `all_intervals`.

Each row separately inherits the continuation guarantee of `IntervalLaunch.joint`. Exactness and global disjointness here concern this first step. The result does not prescribe the initial even row, require all partners to lie in \(Q\), or assert exact four-prime transitions forever.

The general lemma `schedule` handles any finite indexed batch of requests satisfying `PartnerCore.nearby`, including repetitions, if \(2^{21}L^8(2|F|+|G|+9|I|)\le t\). Each forbidden value removes at most two candidate distances, one from each center. Assigning a quartet excludes at most four more values and one more distance, at total cost at most nine.
