# 按结论查找 / Theorem index

下列条目为入口。完整的源码路径、直接依赖和摘要见 [order.json](order.json)，所有实际输出的公理审计见 [axioms.tsv](axioms.tsv)。在下列名称前加 `Barycenter.`，或在清单中按名称检索。只编译脚本中列出的模块，代码注释中的原始分段名仅供溯源。

| 入口 / Entry | 用途 / Scope |
|---|---|
| [Claim](source/TwoPrimes.lean) · [goldbach_of_claim](source/ClaimDescent.lean) | 原始全称目标及其条件性递推。The assumption is essential. |
| [P2.certified](source/P2Certified.lean) · [log](verified/P2Certified.log) | 两个分支的同一族例外及每格标签数。Read [P2](P2.md) and [sieve details](METHOD.md). |
| [Frequencies.Grid.input3](source/FourthThree.lean) · [Chen.signal](source/ChenSignal.lean) · [ChenNumeric](source/ChenNumeric.lean) | 分布输入与筛权证书。The 730-window numerical check is independently reproducible by [recount.py](recount.py). |
| [P2Rows](source/P2Rows.lean) · [ExactOrder](source/ExactOrder.lean) | 实际行列与平均数量级。See [fibers](ROWS.md) and [multiplicities](ABUNDANCE.md). |
| [P2Robust](source/P2Robust.lean) · [P2.support_packing](source/P2Packing.lean) | 在适用格选取素因子互不重叠的票。See [avoidance](AVOID.md). |
| [Overlap.prime_density / many_partners](source/JointOverlap.lean) | 双分支同时精确的正比例结果。Common positive offsets for prime pairs around two centers yield exact barycenters. |
| [Parity.identity](source/ParityCore.lean) · [Parity.no_local_rule](source/ParityExample.lean) | $2P=T-S$ 与同余碰撞。See [signed tests and finite sample](PARITY.md). |
| [Parity.weighted_criterion](source/ParityBalance.lean) · [ParityCapacity](source/ParityCapacity.lean) | 在额外的局部碰撞上界下强制素性。Conditional criteria only. |
| [Bias.bias](source/BiasGap.lean) · [Bias.aggregate](source/BiasTotal.lean) | 零误差两分支的同一批父项，以及各分支独立汇总。The aggregate estimate includes the irregular positions. |
| [Bias.column](source/BiasPartners.lean) · [Bias.launch](source/BiasLaunch.lean) | 逐列保留搭档，首步真素数接可编程路径。First-step exactness and continuations. |
| [Relay.treeTwo](source/P2Paths.lean) · [Shadow.forest](source/Shadow.lean) · [Shadow.block_changes](source/Pad.lean) | 可延续的长度、自由位和区间。See [path quantifiers](SHADOW.md). |
| [RectPrime](source/RectPrime.lean) · [Rect.rank_bound / failure_rank](source/RankPrime.lean) | 在同侧合规直积上，若掩码复秩 $r$ 满足 $(1+r)t^2\le \#F\,L^a$，则有四素数平均下界。The actual prime-parent mask need not have low rank. |
| [RowsPrime.central_rows](source/PrimeRows.lean) | 只排除少数行，同余类内移动到多解格。The allowed shift grows with scale. |

## 逐行、近邻与传递 / Rows, neighbors and paths

| 入口 / Entry | 用途 / Scope |
|---|---|
| [DoubleRows.positive_rows](source/DualRows.lean) · [DUAL](DUAL.md) | 无条件。固定正比例的行，每行固定正比例的实际父标签，同时满足两分支、精确和、真素数两两不同。Only the first child is required to be central. |
| [RowEight.central_rows](source/RowEight.lean) · [ROW8](ROW8.md) | 几乎每行中许多整数中心，两两不同的四素数。Integer parent positions are allowed. |
| [RowEight.Nine.prime_rows](source/NineResult.lean) · [ROW9](ROW9.md) · [Boost.prime_rows](source/BoostResult.lean) · [BOOST](BOOST.md) | 几乎每行中许多真素数首标签。The complementary parent is only required to be coprime to 6. |
| [PrimeIntervals](source/PrimeIntervals.lean) · [PrimeWindows](source/PrimeWindows.lean) · [PrimeShared](source/PrimeShared.lean) | 指定同余窗口内的共享距离、合格行与共同首标签选择。See the quantifier order in common_windows. |
| [IntervalLaunch](INTERVAL-LAUNCH.md) · [IntervalOffsets](INTERVAL-OFFSETS.md) | 同一对共享距离及不同计数顺序。First step exact, all children can continue in two modes. |
| [PartnerCore](PARTNER-CORE.md) · [LocalPartners](LOCAL-PARTNERS.md) · [MovingWindows](MOVING-WINDOWS.md) | 可先留下一批首标签，再指定小模数或移动窗口。Partners may depend on the window and modulus. |
| [Crowding](CROWDING.md) · [RowSpectrum](source/RowSpectrum.lean) | 例外聚集的必要条件和频谱判据。These tests do not rule out the required concentration on their own. |
| [Alignment](ALIGNMENT.md) · [Advantage](ADVANTAGE.md) · [PrimeAlignment](source/PrimeAlignment.lean) · [Routes.switch_path](source/PrimeSwitch.lean) | 无穷路径的自由位、逼近和逐层模式选择。Inspect which fourth-entry and error guarantees are simultaneous. |
| [Forest.either_mode](source/ForestRoots.lean) · [FOREST](FOREST.md) | 先选深度和可达端点，再选后缀。The external estimate is required by the separate four-prime variant. |
| [Disjoint replies](DISJOINT-REPLIES.md) · [Fresh routes](FRESH-ROUTES.md) | 共同选择互不重复的首步，或在给定路径族上逐层分配。The capacity and initial requirements differ. |
| [ChoiceTree](CHOICE-TREE.md) · [EightRoots](EIGHT-ROOTS.md) | 两个分支共八个精确起点，后续无重叠。The modes relax either the fourth factor or the error at subsequent steps. |
| [SharedState](source/SharedState.lean) · [SharedForest](source/SharedForest.lean) · [SYNCHRONIZED](SYNCHRONIZED.md) | 任取一批分散的保留行，共用一条模板。The bounded-error full-prime version is conditional. |
| [EndpointStudy.endpoint](source/FiniteCases.lean) · [FINITE](FINITE.md) | 起点行核验和独立的区间计算。Only the specific Lean statements were kernel checked. |

## 显式前提 / Explicit hypotheses

| 入口 / Entry | 用途 / Scope |
|---|---|
| [ShiftMatrix.prime_rows](source/MaskResult.lean) · [MASK](MASK.md) | 保留两个父素数的位移矩阵条件。The branch labels may differ. |
| [ShiftMatrix.cube_score](source/MaskBound.lean) · [MaskInterval](source/MaskInterval.lean) · [MASK-TRANSFER](MASK-TRANSFER.md) | 完成位移求和，显式联接外部输入。The finite matrix inequality itself has no external analytic premise. |
| [ShiftMatrix.interval_ten_rows](source/TenInterval.lean) · [TEN](TEN.md) | 保留奇异级数并应用十式二阶矩。Common shift for both branches and four distinct central primes per retained parent in each branch. |
| [ShiftMatrix.interval_ratio_rows](source/TenRatio.lean) · [TenMass](source/TenMass.lean) | 除去过密行，保留按原行真实中央标签计的正比例。The two branch subsets may differ, and the interval estimate is still required. |
| [TowerResidues](source/TowerResidues.lean) · [TowerCollision](source/TowerCollision.lean) | 逐层更新禁余类的代价。These finite bounds leave the complete asymptotic induction open. |
| [DENSE](DENSE.md) · [Dense.simultaneous_rows](source/DenseResult.lean) · [Dense.fraction_rows](source/DenseFraction.lean) | 以任意二元掩码处理失效标签，保留双分支同一父标签，同一位移。An explicit conditional fraction with four distinct central child primes in both branches. |
| [Dense.common_rows](source/DenseCommon.lean) | 同一行中全体选出的标签及其双分支共用同一偏移。Conditional fraction of at least 1/1344 of all ordered central prime parents. |
| [Tower.layer](source/TowerLayer.lean) | 逐层反推的单层条件、两个分支出口和禁余类。Each layer still requires the displayed comparison and budget inequalities. |
| [BinaryCorrelation](source/BinaryCorrelation.lean) · [BINARY](BINARY.md) | 互不重叠的二次幂区间检验。A proved equivalence, with the analytic input still open in Lean. |
| [Transfer.IntervalEstimate](source/IntervalEstimate.lean) · [TRANSFER](TRANSFER.md) | 外部算术输入，另见[短区间笔记](SHORT-BOXES.md)。The specialization of the preprint is a parameter. |
| [Spectrum.quantitative_rows and one_third](source/Quantitative.lean) | 假设 DyadicUniformity。The file also contains the unconditional local obstruction and lower bound. |
| [EveryLevel](source/EveryLevel.lean) · [FiberGap.rows, consequences, near](source/IntervalBridge.lean) | 逐点有带宽内解数下界时的筛选门槛和符号差。Under the external estimate the exceptions can be chosen uniformly over admissible shifts and thresholds. |
| [Prime, grid and window correlations](CORRELATION.md) | 四次矩、高峰、无权和带权真素数对小弧等价条件。The signed estimates and Fourier inputs have distinct definitions. |
| [ExactFlow.typical_roots](source/ExactFlowRoots.lean) · [ExactFlow.prime_steps](source/ExactFlowPath.lean) | 在指定均匀性假设下，所选根有无限四真素数路径，误差至多 2。No assertion about every prescribed root or binary sequence. |
| [Tower notes](PRIME-TOWER.md) · [PrimeTower](source/PrimeTower.lean) · [PrimeExits](source/PrimeExits.lean) | 另一条有限深度路线。The finite transitions are verified. The analytic induction in the accompanying note requires separate evaluation. |

## 从精确首步到递推 / The first step

Fix the prime interval in the main statement. Exact labels are produced by common offsets. Simultaneous positive density is obtained using an overlap moment bound. An upper bound on the total number of P₂ tickets and a counting argument remove a small proportion of prime columns and a small fraction of partners in each retained column. At the second scale the half-row numbers for the two children are $p+s$ and $p+s+1$. Each map from $s$ is injective. A sparse forbidden set therefore costs few partners even with $p$ fixed. On a retained child row the discarded label count is at most $20t/\log^5(2t)$. This is eventually smaller than half of the exact first-step lower bound. The surviving labels are precisely what the continuation theorems can use. Later steps may have a semiprime fourth entry.

## 核验边界 / What is checked

部分模块采用独立入口。特别是 JointOverlap 与 RowSpectrum 都定义了 Barycenter.Diagonal.rich，应在不同 Lean 文件中分别导入。复编脚本按各自的依赖顺序逐文件核验。

Use separate Lean entry files for independent branches. In particular, JointOverlap and RowSpectrum both declare Barycenter.Diagonal.rich. A combined import of those modules fails. The replay checks each module against its own listed dependencies.

No numerical experiment establishes the asymptotic estimates. The replay compiles the exact recorded Lean statements and prints selected axiom reports. The text scanner offers an additional diagnostic. Use the hypotheses of each cited declaration when reusing it. In particular, positive density, almost-everywhere estimates and an unbounded shift do not imply the universal target.
