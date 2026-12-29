# 连续分支 1 的构造与带小模数约束的加法引理

**核验边界**　这是纸面论证。下文的高阶矩、上界筛、选距和数论归纳没有整体移入 Lean。本文只处理固定深度、可选择起始真实父标签、连续选择 e=1 的结论，第 6 节还允许在任一层用 e=0 结束。它没有证明对所有输入或所有分支的原题。文末列出可以独立核验的 Lean 环节。下面所有隐含常数都允许依赖预先固定的深度。log 为自然对数。

## 1. 目标和量词

固定整数 H≥1。取充分大的整数 X，L=log X，T=log L，W=∏_{p≤T} p，D_j=4^j W，I_j={x∈ℕ: 16·2^j X≤x+1≤17·2^j X}，ρ=(W/φ(W))/L。下标 p 出现在欧拉积或质因子和中时只取素数。由初等 Chebyshev 界 W≤L^C，C 为绝对常数。Mertens 乘积界给出 ρ≍log T/L。

欲构造集合 B_j⊆I_j，j=0,…,H，各由素数构成，所有 x∈B_j 均满足 x≡−1 mod D_j。存在与 x 无关的正整数 δ_j，使

    x∈B_j  ⇒  2x+1±δ_j∈B_{j+1}        (j < H).

令 m_j=2^(H−j+1)−1，则 |B_j| ≫ (X/D_j)ρ^{m_j}。

取 p,s∈B_0 不同，n=p+s。第 j 层的两个当前素数 x,y∈B_j，行号 x+y。e=1 时用 q=2x+1+δ_j，r=2x+1−δ_j。两者都是素数，且其关于 2(x+y)+2 的补项恰为 2y+1−δ_j 和 2y+1+δ_j，均在 B_{j+1}。q≠r，q+r=4x+2，两个都居中。因此从同一父标签出发，可以在所得分支 1 下任选正负号，连走 H 层，每步均为四真素数、误差零。符号选择并不等同于把 e 选成 0。所有中间子标签与补项可以继续使用。不同起始标签的数量级由 |B_0|(|B_0|−1) 直接给出。

这类固定有限素数形状也可用强线性方程组定理讨论。下面追求的特性是集合大小下界、各层共用固定距离、只用已具备的单频素数比较作为主要解析输入。未作全球首创主张。

## 2. 单次转移所需的加法估计

固定 j≥1。设 B⊆I_j 中所有元素都 ≡−1 mod D_j。假定有常数 M,C_0，满足

* |B|≥X/L^M。
* 对下面出现的 z=L^{O_H(1)} 和所有无平方因子的 d（素因子在 (T,z] 内、ω(d)≤⌈T⌉），任意余类 a 都有 |B∩(a mod d)|≤C_0 |B|/d。

断言满足 (x+y−2)/4 是素数的有序对 x,y∈B 至少有 ≫ρ |B|² 个。这里不预设 B 的素数性。由于 D_j=4D_{j−1}，对所有这些配对 g=(x+y−2)/4 是 I_{j−1} 中的整数，且 g≡−1 mod D_{j−1}。特别地，g 避开 W 的全部素因子。

### 单频比较

取 N=C_H X 整数，C_H 为足够大的固定整数，覆盖全部所需区间。用 RoughFourier.lean 的 primes_fourier 与 level_exists，取固定 A>M+4，得到 L^{O_H(1)} 量级的 z>T，使

    sup_α |Σ_{1≤g≤N} (1_{(g,∏_{p≤z}p)=1} − V(z)1_{g 素}log g) e(αg)| ≪ N/L^A,
    V(y)=∏_{p≤y}(1−1/p),   e(v)=exp(2πiv).

用 x+y=4g+2 的单位圆正交性，以上误差与 (Σ_{x∈B} e(αx))² 配对。Parseval 后总误差 ≪N|B|/L^A。于是只须证明粗数对数 ≥ (1/2) |B|² V(z)/V(T)。这远大于上述误差，因为 V(z)/V(T) ≫1/log z。再用 log g≪L 得断言。

### 粗数对计数与截断

写 P={p:T<p≤z}，a_p(x,y)=(1−p 1_{p∣x+y−2})/(p−1)。定义 a_S=∏_{p∈S} a_p，d_S=∏_{p∈S} p。对 x,y∈B 有

    1_{g 粗} V(T)/V(z)=∏_{p∈P}(1+a_p(x,y)).

令 K=⌈T⌉。在 B×B 的平均中，|S|>K 的项总绝对贡献为 o(1)。事实上固定 x，展开 |a_p|≤2/p+1_{p∣x+y−2}。若某个乘积分支要求 d_R∣x+y−2，则 x+y−2 为正且 ≪_H X，所允许的 y 至多 O_H(X/d_R) 个，包括 d_R>X 的情况。故

    E_{y∈B}|a_S(x,y)| ≪ L^M 3^{|S|}/d_S.

求和用 Σ_{p≤z}1/p=O(log T)，余项 ≪L^M Σ_{r>K}(C log T)^r/r!=o(1)，因为 L=exp T。

### 小模数的高阶矩

对 0<|S|≤K，令 F_S(y)=E_{x∈B} a_S(x,y)。若 p∈S，固定其余剩余类后，F_S 在模 p 方向均值零。对每个 y，由第二个假设，把一个周期上关于 x 的绝对值和算出

    |F_S(y)| ≤ C_0 2^{|S|}/d_S ≤ C_1^{|S|}/d_S,

其中单个模 p 上的绝对值和恰为 2。令 F=Σ_{0<|S|≤K} F_S。取偶数 m=2⌈T/2⌉。对 Y 在整段 [1,N] 上均匀取值，展开 E F(Y)^m。各项周期 ≤z^{Km}=exp(O_H(T³))，展开项数至多 exp(O_H(T³))，绝对值总上界也可用这个量。将每项换成完整周期均值的总误差 ≤exp(O_H(T³))/N=X^{−1+o(1)}。若一个素数仅属于 m 组选集中的一组，该项完整周期均值为零，理由是 CRT 和刚才的零均值。

取任意固定 R>1。剩余项中总选中次数 ≥m，每个素数要么不出现、要么出现至少两次。给每次出现加一个因子 R，再去掉行数和非空限制，得到

    E |F(Y)|^m ≤ X^{−1+o(1)} + R^{−m}
      ∏_{T<p≤z} (1+Σ_{i=2}^m binom(m,i)(C_1 R/p)^i)
    ≤ X^{−1+o(1)} + R^{−m} exp(O_{C_1,R}(m²/(T log T))).

最后一步用 m/p≤2、Σ_{p>T}p^{−2}≪1/(T log T)，后者由 Chebyshev 界分段即可。先固定 R 足够大，后取 X 足够大。由 Hölder，

    E_{y∈B}|F(y)| ≤ (N/|B|)^{1/m} (E |F(Y)|^m)^{1/m}
                    ≤ exp(M+o(1)) (1+o(1))/R.

使此式 <1/4，再计入截断尾项即得所需粗数下界。这里绝不能把 B 当作所有模数上均匀分布的集合，实际只用到了逐剩余类上界。

## 3. 小模数上界与奇异因子的控制

以下给出为何第二节的剩余类上界可在每步保持。B_j 中的元素必须使一族 m_j 个整数仿射式 a_i q+b_i 都取素数值。斜率是有界的 2 的幂，截距 O_H(X)，在整段 I_j 上这些形式的值介于 c_H X 和 C_H X 之间。每一对不同形式的行列式 Δ_{ii′}=a_i b_{i′}−a_{i′} b_i 非零，且

    Σ_{p>T, p∣Δ_{ii′}} 1/p = O_H(1).

只要求 B_j 包含于这个形状的解集。另有 |B_j|≫(X/D_j)ρ^{m_j}。给定第二节中的 d,a，经 CRT 后 q 在一个模 D_j d 的余类内。因为 d≤z^K=exp(O_H(T²))，参数区间长度 Y≍X/(D_j d)=X^{1−o(1)}，而 Σ_{p∣d}1/p≤K/T≤2。下面仅筛 T<p≤Z_0、p∤d、且不整除任何行列式的素数。每个这样的 p 恰好有 m_j 个禁止剩余类。

### 初等上界筛细节

简记 m=m_j。置 R=⌊X^{1/10}⌋，Z_0=R^η，η>0 为依赖 H 的小常数。对每个可用 p 定义

    f_p(v)=(m−p1_{v 被禁 mod p})/(p−m),    g_p=m/(p−m).

这里 v 是 q 所在等差数列的整参数。完整周期上 f_p 的均值为零，二次均值为 g_p，|f_p|≤1。对这些可用素数组成的无平方因子数 d′≤R，把 f_{d′}=∏ f_p、g_{d′}=∏ g_p 延乘，含 d′=1。设 G=Σ g_{d′}。通过全部筛选的 v 有 Σ f_{d′}(v)=G。平方展开，非对角在完整周期上均值零，对角均值为 g_{d′}。每对周期 ≤R²，至多 R² 对，总边界误差 O(R^4)。故幸存数 ≤Y/G+O(R^4)。

完整欧拉积 ∏(1+g_p)≍_H (log Z_0/log T)^m，由 Mertens、二次项的可和性以及被去除素数的倒数和有界得到。按 g_{d′} 为权，在完整乘积上 log d′ 的均值为 Σ m(log p)/p ≪_H log Z_0。取 η 小，使该均值 ≤(log R)/2，Markov 给 G 至少为完整乘积的一半。于是幸存数 ≪_H Yρ^m。每个素数值 ≫_H X，因此所需的素数元组全部存活。这给出 |B_j∩(a mod d)|≪_H|B_j|/d。没有使用任意平移素数组的渐近公式。

### 删除异常距离

给定任意固定 A>0，可取固定 C=C(A,H) 足够大，使得 1≤|n|≤C_H X 中违反 Σ_{p>T,p∣n} 1/p≤C 的整数至多 O_H(X/L^A) 个。证明对正 n 用

    Σ_{n≤C_H X} exp(T Σ_{p>T,p∣n}1/p)
      ≤ C_H X ∏_{T<p≤C_H X} (1+(exp(T/p)−1)/p)
      ≪_H X.

先把每个局部因子写成 1+(exp(T/p)−1)1_{p∣n} 再展开即可。尾积有界利用 T/p≤1、Σ_{n>T} 1/n²≪1/T。用 Markov 及 exp T=L 结论成立。负数同理。任何有限族非恒定整数线性式同时服从此结论，只需值域在上述范围内，并删除每式至多一个零点。

## 4. 归纳闭合

基例 B_H 为 I_H 中 ≡−1 mod D_H 的全部素数，只有一个形式 q。D_H≤L^{O_H(1)}，Siegel–Walfisz 在两端相减给出 |B_H|≫X/(φ(D_H)L)=(X/D_H)ρ。无行列式条件。

从 B_j 构造 B_{j−1}。使用第二节且 m=m_j，得到至少 ≫ρ|B_j|² 个有序对 x,y，其中 p=(x+y−2)/4 是素数。去掉 x=y 只损失 O(X)。由对称性可只计 x>y。令 δ=(x−y)/2，是 D_j/2 的倍数，0<δ≪_H X。一个距离下的配对与 p 一一对应。欲在下一层强制素性的形式取

    p,   a_i(2p+1+δ)+b_i,   a_i(2p+1−δ)+b_i    (1≤i≤m).

不同式的行列式中，同号两个子式给旧行列式的两倍，因 T>2 不引入新的大素因子。异号两个子式给常数项加上 ±4a_i a_{i′}δ。与 p 配对则给 b_i+a_i(1±δ)。后两类都是非恒定线性式。由第三节可删除 O_H(X/L^A) 个距离，保证所有行列式非零且大素因子倒数和有界。每个距离至多贡献 O_H(X) 对，取 A 比 2M+3 大即可使损失为 o(ρ|B_j|²)。

剩下的距离数 O_H(X/D_j)，故有某个 δ_{j−1} 给出不同父素数集合 B_{j−1}，其大小至少为

    ≫_H (D_j/X)ρ |B_j|² ≫_H (X/D_{j−1})ρ^{2m+1}.

因 x,y∈I_j，它们的父标签 p 对应的 p+1=((x+1)+(y+1))/4 正好落在 I_{j−1} 所需区间。新式的斜率和截距保持所需界。若需验证在整段 I_{j−1} 上各式均为正且 ≍_H X，可以选 B_{j−1} 中任意一点。在该点，深度 i 的形式加 1 至少为 16·2^{j−1+i}X。其在整段的变化至多 2^{j−1+i}X。上界同理。这样归纳可重复 H 次。

## 5. 使用边界与可复查依据

* 单频素数与粗数的比较来自[RoughFourier](source/RoughFourier.lean) 中 primes_fourier 及 Level 的尺度选择，依赖迁移的 AnalyticNumberTheory-Lean。这里不假设 U³ 或任意阶高阶均匀性。
* 其余纸面输入为 Chebyshev、Mertens、Siegel–Walfisz、Parseval、CRT、Hölder、Markov。第二节密集子集上的高阶矩是用于粗数模型的有限乘积估计，未直接对素数函数作高阶均匀性假设。
* 固定深度 H 的所有常数都允许随 H 变化。没有统一的无穷路径结论。当前方式在反推 e=0 时，若两个子素数同为 −1 mod 4，则它们的和不被 4 整除。因此不能直接套用同一个构造得到任意二进制字。
* 单步的无条件 Lean 真素数结果仍以 PrimeWindows.lean 和 PrimeShared.lean 为准。下文另外列出有限转移的验证状态。

## 6. 每一层都另备一条 e=0 的出口

在第 4 节的每一轮，用下述加强取代只保留 e=1 距离的做法。基例仍只有一个形式，递推中的形式个数改为 m_H=1，m_{j−1}=2m_j+3，所以 m_j=2^(H−j+2)−3。各次筛选都只需要固定个数的形式。

一次反推后，暂记父素数集合为 P，取 t=2^{j−1} X。P 满足第 4 节原来的下界，全部 ≡−1 mod D_{j−1}。去掉 (16t,17t] 以外的至多两个端点，再去掉不在 Diagonal.rich t 的素数。对任何预先指定的常数 A，RowSpectrum.rare_loss 和 lost_card 给出总共损失 O_A(t/log^A t)+2 个。取 A 足够大，仍有至少 |P|/2 个素数。每个保留的 p 都有至少 48t/(16 log²(48t)) 个正距离 v，使 2p±v 都是素数且较大者不超过 48t。较小者至少 4p−48t>16t，故两者都避开 W 的素因子。

这些 v 同时落在一个与 p 无关的集合 U，要求 1≤v≤48t，且每个素数 ℓ≤T 都不整除 (−2+v)(−2−v)。模 2 允许奇数，模奇素数 ℓ 需排除两个不同余类。CRT 给

    |U| ≤ (48t+W) · (1/2) ∏_{3≤ℓ≤T, ℓ 素}(1−2/ℓ) ≪ t V(T)^2.

已知本轮 e=1 距离 δ_{j−1} 后，把两个新形式 2p±v 加入要保存的形式清单。二者之间的行列式是 ±4v，各自同旧式的行列式均为 v 的非恒定线性式。第 3 节的尾界对所有已选 δ_{j−1} 一致，可删除 O_H(t/L^A) 个坏距离，使每个保留的 p 至少还拥有 48t/(32 log²(48t)) 个可选距离。对 U 双重计数可选一个共用 v，使留下的父集 B_{j−1} 的大小 ≫_H |P|/(V(T)² L²)=|P|ρ² 乘一个正的常数。正是递推中另加两个形式所需的代价。两个附加形式在整段的值均 ≍_H X，理由同第 4 节。

若 p,s 是该层任意两项，两个正负距离同时可用，所以 2p+v 与 2p−v 是 2(p+s) 的真分拆，且都是中央标签，和为 4p。相应有限引理见 RowSpectrum.lean 的 Diagonal.cross_exact。e=1 的两项继续进入下一层。可行分支字包括 1^H 以及 1^j0（0≤j<H），路径中每个非末节点都同时有 e=0 和 e=1 的真四素数精确解。未证明在选择 0 之后还可继续。上面两种构造均只保证某些起始标签，未覆盖全部实际标签。

## 7. Lean 复查清单

* PrimeTower.lean 只导入 RowSpectrum。track 与 extension 核验第 1 节的路径和第 4 节的反推计数。from_rough 由已验证的单频估计推出粗数对数量上界，写成「分布误差 + 4 log X 乘素数对数量」的形式，其中 X 是当前层区间的尺度。allowance 与 extend_from_sieve 将对角、坏距离及所需增量并入一个显式充分条件。[编译记录](verified/PrimeTower.log)。
* PrimeExits.lean 导入 PrimeTower、PrimeIntervals。both_track、pool_loss、zero_choice、two_branches 把第 6 节的端点损失、距离筛选和出口一并核验。[编译记录](verified/PrimeExits.log)。两个模块的公理审计只列 propext、Classical.choice、Quot.sound。
* 这些都是有限归约。第二节粗数对计数的数论下界、第三节上界筛与异常距离估计、整个随 X 趋大的归纳并未由这两个模块证明。尤其 two_branches 尚需 hr、hu、hb 等明确前提。

* TowerMoment.lean 只导入 Mathlib。Barycenter.TowerMoment.mass 给出第 2 节的有限高阶矩及截断估计。把所有素数子集的权重对 B 中的 y 求和，在明确的局部上界、周期抵消及两项数值条件下，总和至少为 |B|/2。
严格编译[编译记录](verified/TowerMoment.log)。moment_exp 先按素数的出现列展开，去掉单次出现项后得到 exp((mR)² exp(C) Σ a_p²) 的欧拉积上界。of_block 控制不满周期的误差，small_moment 与 long_bound 分别使小模数和尾项的绝对损失至多 |B|/4。审计仅有三项标准公理。此文件不包含具体筛权的剩余类计数和渐近参数选择。
* TowerKernel.lean 只导入 TowerMoment。Barycenter.TowerMoment.count_pairs 已严格证明，取任意非空 B⊆[2,N)、素数集 P⊆[2,z]，若 Distribution 和 Budget 成立，则至少 (|B|²/2)∏_{p∈P}(1−1/p) 个有序对 x,y∈B 满足对每个 p∈P 都有 x+y≢2 mod p。
Distribution 仅对至多 K 个素数的乘积 d 要求各相应剩余类上界 W|B|/d。Budget 是显式数值不等式。小模数使用 3W/p 的局部上界，单次出现项按模 p 的唯一根消掉整周期，零头上界 z^(mK)。大模数不设分布条件，直接将 y 映入 [1,2N/d] 的商。[编译记录](verified/TowerKernel.log) 列出八项标准公理审计，均 exit=0。
* TowerBridge.lean 导入 TowerKernel 与 PrimeExits。Barycenter.Tower.rough_lower、extend_from_sieve_counted、two_branches_counted 已通过严格核验。现在反推无需预设任何粗数对数下界，可以从至多 K 个素数乘积下的单剩余类上界和显式参数预算出发，得到真正素数的父集以及两种分支的精确出口。
[编译记录](verified/TowerBridge.log) 审计仅列三项标准公理。P 取所有不整除 D 的 z 以内素数。整除 D 的素因子由上层成员条件自动避开。仍要求 Distribution、Budget、ready、筛后总量不等式、禁距与出口输入。完整的全层渐近归纳尚未在 Lean 内完成。
* TowerDistance.lean 只导入 TowerKernel。Barycenter.TowerMoment.conflict_bound 无条件控制第 3 节的坏距离。给定 1≤T，P 是任何有限的、大于 T 的素数集，cost(n) 是 P 中整除 n 的素数的倒数和。若集合 S 上的 J 个整数函数都分别单射且绝对值≤N，则至少一个函数取零或取值代价大于 C 的距离至多 J(1+2N exp(e−TC)) 个。
cost_moment 对 1≤n≤N 给出 Σ exp(T cost(n)) ≤ N exp(e)。square_tail 仅用整数倒数平方和的望远镜估计。取 T=⌊log log X⌋ 则可压到任意预设负对数幂，五项审计通过，见 [编译记录](verified/TowerDistance.log)。
* TowerSieve.lean 导入 TowerKernel。Barycenter.TowerMoment.filtered_upper 对任意有限素数集及每个 p 的 b_p≤p/2 个禁余类，若 1<R 且 2Σ_p (b_p/p) log p ≤ log R，则在 [0,N) 中避开这些余类的任意集合 A 满足 |A|∏_p p/(p−b_p) ≤ 2N+4R⁴。
此处把式中 b_p/p 写成等价的 g_p/(1+g_p)，其中 g_p=b_p/(p−b_p)。complete 核验整周期乘积，orthogonal 核验交叉项，second_moment 给出误差 2R⁴，expense 给出完整乘积下的精确对数矩，gain_lower 用它保留至少一半主项。[编译记录](verified/TowerSieve.log) 五项审计均为标准三公理。
* TowerDistribution.lean 导入 TowerSieve。Barycenter.TowerMoment.distribution 严格给出第 2 节所需的 Distribution。若 B⊆[3,N)、每项 ≡−1 mod D，在 Q 中每个素数避免 m 个指定余类，且所有 q∈Q 均不整除 D、q≥2m，则可按上界筛与显式数值条件给出联合剩余类上界 W|B|/d。
步长中的额外模数 d 至多由 K 个介于 T 与 z 间的不同素数组成。剔除它们的欧拉积损失至多 exp(2mK/T)。记 G=∏_{q∈Q} q/(q−m)。预算为 (2⌊N/D⌋+(2+4R⁴)z^K)exp(2mK/T) ≤ W|B|G 以及 2Σ_{q∈Q}m(log q)/q ≤ log R。核验[编译记录](verified/TowerDistribution.log) 六项通过。

## 8. 新的距离选择法，可用任意禁余类表代替行列式

不必展开各层的整数仿射形式。对筛素数 p>T，令 F_p⊆ℤ/pℤ 为任意指定的至多 J 个余类，且 X 是正整数。满足下式的 0≤d<X 的个数至多

    Σ_{p∈P,d mod p∈F_p} 1/p ≥ 2
    #bad ≤ X (J Σ_{p∈P}1/p²)^T + (J Σ_{p∈P}1/p)^T.

证明只用有限归纳。写 A=J Σ 1/p²，B=J Σ 1/p。若 S⊆[0,X) 全部同余 mod D，且每个元素在不整除 D 的素数上的剩余代价至少 1+r/T，则 |S|≤(X/D)A^r+B^r。r=0 直接数一个余类。对 r+1，每个元素以总权至少 1 落入某个 p∤D 的一条禁类，对每个 p 至多 J 条，单条权为 1/p。分组后模数变成 Dp，代价损失至多 1/T，所以归纳上界是 (X/(Dp))A^r+B^r，按 1/p 相加即得。取 D=1,r=T 完成证明。给定 T=⌊log log X⌋，P 中素数不超过 X^C，J、C 固定。因 Σ 1/p²≤1/T 且 Σ 1/p≤O_C(log X)，上界为 O_{J,C,b}(X/log^b X) 对任意固定 b 均成立。

应用于连续反推，维护的是每个 p 的 m 个禁类 E_p。对父标签 x，若子标签 2x+1±d 均避开 E_p，则 x 避开所有 (u−1±d)/2（u∈E_p）。另需 x 为素数，避开 0。这 2m+1 个类重合只可能在 d≡±(u−1) 或 2d≡u−v，至多 J=2m+m² 个类。选取总损失小于 2 的距离，可以丢掉所有碰撞素数，损失至多常数乘子，下一层仍保持 2m+1 个禁类。再选 e=0 出口时附加 ±v/2，碰撞由 v=0 或 v 等于旧禁类的正负两倍造成，完全相同的论证适用。无需维护整数行列式大小或非零。第 3 节原有的整数行列式路线仍独立有效。
* TowerResidues.lean 导入 TowerDistance、TowerDistribution。Barycenter.TowerMoment.charged、rare、rare_explicit 已严格通过，无需禁余类来自某个固定整数线性式。设 1≤T、P⊆(T,Z] 为素数集，每个 p 上任意指定至多 J 个余类 F_p。0≤d<N 且 Σ_{p∈P,d mod p∈F_p}1/p≥2 的距离个数至多 N(J/T)^T+(J(1+log Z))^T。
递推只要求候选同余 mod D，每细分到一条新禁类，步长乘 p，未计代价最多减少 1/T。上式无隐藏常数，六项审计日志见 [编译记录](verified/TowerResidues.log)。
