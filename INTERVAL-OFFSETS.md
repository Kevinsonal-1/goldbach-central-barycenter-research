# 公共距离的数量与逐标签选择 / Counting shared distances and choices per label

[IntervalOffsets.lean](source/IntervalOffsets.lean) imports [IntervalLaunch](source/IntervalLaunch.lean). The progression windows, labels and continuation modes are those in [INTERVAL-LAUNCH.md](INTERVAL-LAUNCH.md). The names below are in Barycenter.IntervalLaunch.

## 中文

任取固定自然数 $b,v,B,C,D$，写 $L=\log t$。对所有充分大的 $t$、所有 $16t\le u$、$u+h\le17t$、$hL^b\ge t$、$1\le d\le L^b$、$(r,d)=1$ 的窗口，同时有以下两种计数结论。

* **many_distances** 给出至少 $t^2/(4L^4)$ 组不同的有序距离对 $(w_0,w_1)$。每一组都适用于至少 $t/(65536L^{2b+8})$ 个不同的偶数行，每行至少 $t/(1073741824L^{4b+16})$ 个有序首标签。行和标签可随距离对改变。
* **many_per_parent** 反过来先给出至少 $t/(131072L^{2b+8})$ 个不同偶数行，再在每行给出至少 $t/(2147483648L^{4b+16})$ 个首标签。此后每个标签在每个分支均有至少

$$\frac{t}{216172782113783808\,L^{6b+28}}$$

个不同的正距离可选，两个分支可以独立选择。常数换算见 **cost_formula**。这项结论不要求其他标签同时使用这些距离。

两个结论中，所选行 $n$ 位于 $(2u,2u+2h]$ 且 $n\equiv 2r\pmod d$。首标签 $p$ 与 $n-p$ 是指定窗口同一余类中的不同中央素数。首步 $q,z=2p+e\pm w_e$ 给出零误差的四真素数解。两项及其互补项都是保留标签，每行共享同一个可编辑路径模板，后续每步可任选误差至多 2 的 $3+P_2$ 或误差至多 $s/(\log s)^v+2$ 的四真素数模式，其中 $s$ 是当步尺度。两个分支、两种父标签方向都有效。所选行与标签仍有例外。

证明先在完整距离对矩形中对每个位置的贡献求和，得到有足够多首标签的距离对数。再将距离对与行的关联表、距离对与首标签的关联表分别交换求和顺序。筛去贡献过低的行和标签后，投影到任一分支时，每个距离至多对应 $48t$ 个有序距离对。

## English

Fix natural numbers $b,v,B,C,D$ and put $L=\log t$. Both statements hold for every sufficiently large $t$ and every window with $16t\le u$, $u+h\le17t$, $hL^b\ge t$, $1\le d\le L^b$ and $\gcd(r,d)=1$.

* **many_distances** gives at least $t^2/(4L^4)$ different ordered pairs $(w_0,w_1)$. Each pair works on at least $t/(65536L^{2b+8})$ different even rows and at least $t/(1073741824L^{4b+16})$ ordered first labels per selected row. The rows and labels may depend on the pair.
* **many_per_parent** chooses at least $t/(131072L^{2b+8})$ even rows and at least $t/(2147483648L^{4b+16})$ first labels on each row. Each such label then admits at least $t/(216172782113783808\,L^{6b+28})$ different positive distances per branch, independently selectable between the two branches. The constant is checked in **cost_formula**. Different labels can use different distances.

Selected rows $n\in(2u,2u+2h]$ satisfy $n\equiv2r\pmod d$. Both $p,n-p$ are distinct central primes in the prescribed window and residue class. The first step $q,z=2p+e\pm w_e$ is exact and gives four primes. Both entries and both complements are retained labels. A common editable template on each row supports both branches and both parent orientations. At each later step of scale $s$, one may select $3+P_2$ with error at most 2 or four primes with error at most $s/(\log s)^v+2$. Exceptional rows and labels remain.

The proof counts contributions to the full rectangle of distance pairs. It then reverses the order of summation over the distance-row and distance-label incidence tables. After discarding rows and labels of low contribution, each coordinate projection has fibres of size at most $48t$.
