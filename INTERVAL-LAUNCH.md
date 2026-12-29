# 指定区间与同余类中首步零误差的永久传递 / Exact first steps and permanent continuation in progression windows

[IntervalLaunch.lean](source/IntervalLaunch.lean) extends [PrimeIntervals](source/PrimeIntervals.lean) and [PrimeAlignment](source/PrimeAlignment.lean). All local names are under Barycenter.IntervalLaunch.

## 中文

**interval_launch**　任取固定的自然数 $b,v,B,C,D$。令 $L=\log t$。对所有充分大的 $t$，再任取

$$16t\le u,\qquad u+h\le17t,\qquad hL^b\ge t,\qquad 1\le d\le L^b,\qquad \gcd(r,d)=1.$$

存在**同一对正距离** $w_0,w_1$，以及至少 $t/(65536 L^{2b+6})$ 个不同的偶数行 $n\in(2u,2u+2h]$，均满足 $n\equiv2r\pmod d$。两个距离在整个选出的行集合上共用。每行至少有 $t/(1073741824 L^{4b+12})$ 个不同的有序首标签 $p$，满足以下各项。

* $p,n-p$ 是 $(u,u+h]$ 中不同的中央素数，均模 $d$ 同余于 $r$。
* 两个分支 $e=0,1$ 同时成立。令 $m=2n+2e$，$q=2p+e+w_e$，$z=2p+e-w_e$。则 $q,z$ 不同且都在中央，$q+z=4p+2e$ 完全精确。$q,z,m-q,m-z$ 均为真素数，四个标签都属于下一行的保留集合。父标签改取 $n-p$ 时同样成立。没有要求这四个数彼此全异。
* **joint** 和 **trail** 给出永久延续。给定父行 $n$，两个分支的子半行号为 $n,n+1$，子尺度为 $s_0=8t$。对于允许的掩码和任意目标串，同一个模板同时服务这两个子半行、全部保留标签，因而也服务所选的每个 $p$ 产生的四个子标签。模板可随父行改变。任意模式串都有效，不同起始标签可以有不同模式串。
* 后续第 $k$ 步的尺度为 $s=2^ks_0$。可任选三真素数且第四项大于 1、按重数计至多含两个素因子，误差至多 2，或四项都是真素数，误差至多 $s/(\log s)^v+2$。每步传给下一层的标签都是真素数分拆的中央首项。

对于掩码 $M$，每个 $k$ 都需满足 $2^{|M\cap[0,k)|}\le(\log(2^ks_0))^B$。可同时任意指定全部掩码位。每个前缀中未掩码的 $g$ 位里，若与目标匹配的有 $a$ 位，则 $2a+1>g+\sqrt g$。随后还可按 Pad 规则修改至多 $D$ 段，起于深度 $k$、长度为 $w$ 的段需满足 $2^w\le(\log(2^k s_0))^C$。这保留后续传递保证，匹配下界针对额外修改前的串。

证明在 PrimeIntervals 的素数族构造中保留公共距离。固定分支和正负号后，映射 $p\mapsto 2p+e\pm w_e$ 在候选首标签上是单射，所以每个丢失的子标签最多删去该类中的一个父标签。再用更强的行例外界控制四次删除。互补标签由翻转封闭性保留。PrimeAlignment 的邻域同时包含两个相邻子半行，由此得到共同模板。

**边界**　行和标签由定理选出，不能任意指定。零误差四真素数的保证在首步。后续逐步二选一，未证明每步都能兼有四真素数和原题的常数误差。

## English

**interval_launch** fixes natural numbers $b,v,B,C,D$. For all sufficiently large $t$, put $L=\log t$ and take any $16t\le u$, $u+h\le17t$, $hL^b\ge t$, $1\le d\le L^b$ and $\gcd(r,d)=1$. A common pair of positive distances $w_0,w_1$ works on at least $t/(65536 L^{2b+6})$ different even rows $n\in(2u,2u+2h]$ with $n\equiv2r\pmod d$. On each selected row at least $t/(1073741824 L^{4b+12})$ distinct ordered first labels $p$ work. Both $p,n-p$ are distinct central primes in $(u,u+h]$ congruent to $r$ modulo $d$.

For both $e=0,1$, put $m=2n+2e$, $q=2p+e+w_e$ and $z=2p+e-w_e$. Then $q,z$ are distinct and central, $q+z=4p+2e$, and $q,z,m-q,m-z$ are prime and retained for the next level. The reflected parent $n-p$ works too. Pairwise distinctness of all four entries is not claimed.

**joint** and **trail** start from child half rows $n,n+1$ at scale $s_0=8t$. For any allowed mask and binary target, one template works for both children and all retained labels on them. It can depend on the parent row. Each starting label may use an arbitrary sequence of mode choices. At continuation step $k$ put $s=2^k s_0$. One can choose three primes and a fourth term greater than 1 with at most two prime factors counted with multiplicity, with error at most 2. Alternatively one can choose four primes with error at most $s/(\log s)^v+2$. The carried label remains part of a central prime pair.

The mask satisfies $2^{|M\cap[0,k)|}\le(\log(2^k s_0))^B$ for every $k$. All masked digits can be assigned simultaneously. If a prefix contains $g$ unmasked entries of which $a$ match the target, then $2a+1>g+\sqrt g$. Up to $D$ additional Pad edits are allowed, each of length $w$ at depth $k$ with $2^w\le(\log(2^ks_0))^C$. Continuation survives these edits. The match bound applies before them.

The proof retains common distances in the prime-family construction of PrimeIntervals. For a fixed branch and sign the map $p\mapsto2p+e\pm w_e$ is injective on candidate labels. A stronger row exception bound controls the loss from all four maps. Reflection preserves retained labels. The neighbourhood in PrimeAlignment covers both adjacent child half rows, giving the common template.

The theorem selects the rows and labels. Only the initial step is guaranteed to have both zero error and four primes. Subsequent mode choices do not establish the original four-prime statement at bounded error.
