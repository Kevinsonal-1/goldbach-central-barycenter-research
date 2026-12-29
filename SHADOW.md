# 可编程路径与行区间 / Programmable paths and intervals of rows

[Shadow.lean](source/Shadow.lean) · [Pad.lean](source/Pad.lean) · [P2Rows.lean](source/P2Rows.lean)

## 中文

定理均在 `Barycenter.Shadow`。A、B、C、D 为任意预先固定的自然数，log 是自然对数。尺度 t 上的半行号 i ∈ [4t,5t) 对应偶数 2i。第 k 层尺度 s = 2ᵏt，沿数字 e ∈ {0,1} 从半行号 j 到 2j+e，实际偶数从 N = 2j 到 m = 2N+2e。

* `forest A B` 在每个充分大 t 排除至多 t/(log t)ᴬ 个初始半行号。每个保留起点都适用于每张满足下述条件的位表 M。前 k 步有 r 个可编程位时，对所有 k 要求 2ʳ ≤ (log(2ᵏt))ᴮ。对每张表存在一条公共基准串，表中位置的**所有无限赋值同时**成功，其余数字取基准串的值。`programmed` 和 `powers_spaced` 允许指定第 1、2、4、8、… 步，取 B=2。这里没有预设完整射线。
* `block_changes A B C D` 在同样的例外数上界下，把每个保留中心 i 扩为所有 |j−i| ≤ (log t)ᶜ 的起点，共用一条基准串。完成可编程位赋值后，还能任意改写至多 D 个连续数字块。自第 u 层开始的块长 w 需满足 2ʷ ≤ (log(2ᵘt))ᶜ。另见 `one_template` ，对邻近可用中心及 spaced M 掩码允许任意 D 个单点修改。每条所得路径在每一层还保证当前半行号周围半径 (log s)ᶜ 的整段半行都好。`strongZone` 的边要求两个端点分别在相邻层的区间内。
* 每个好行保留的 `labels` 是中央真素数分拆的首项，至少 s/(32(log s)²) 个，最多丢失该行中央首项数的 1/(log s)⁵。对每个保留标签 p 和每个模 3 容许的 y = 4p+2e+2h−6（0 ≤ h ≤ 6，3 ∣ m 或 y ≡ m mod 3），可继续的不同 q 多于 s/(4·10¹²(log s)⁴)。q 在下一行的保留集合中，q、m−q、r 是素数，q ≠ r，q+r = y，m−r > 1 按重数至多含两个素因子，任一素因子 ℓ 满足 s < ℓ¹²。`track` 从每个保留初始标签永久传递，每步可令 |q+r−4p−2e| ≤ 2。
* `all_intervals A B C D` 在每个充分大偶数 n 的 n/(log n)ᴬ 范围内给出上述中心 2i，t = ⌊n/8⌋。中心可以不同于 n。`every_prefix` 对任意固定 t 和 i∈[4t,5t)，在其所有充分深后代区间内保证能重新起步，没有保证前几层连通。`sparse_fixed_tube` 说明抽象稀疏计数允许整条固定射线及其幂次邻域全部落入例外。它不描述真实素数例外。逐点覆盖和第四项必为素数仍未解决。

## English

All statements are in `Barycenter.Shadow`. Fix arbitrary natural numbers A, B, C, D. Logs are natural. At scale t the half-row i ∈ [4t,5t) denotes the even integer 2i. At level k the scale is s = 2ᵏt. A bit e ∈ {0,1} moves half-row j to 2j+e, hence N = 2j to m = 2N+2e.

* `forest A B` excludes at most t/(log t)ᴬ starting half-rows at every sufficiently large t. Every retained root works for every mask M such that 2ʳ ≤ (log(2ᵏt))ᴮ for every k, where r counts programmable bits in the first k steps. For each mask there exists a common base string. **All infinite assignments at masked positions** work simultaneously, with the other digits taken from the base string. `programmed` and `powers_spaced` allow steps 1, 2, 4, 8, … with B=2. The entire ray cannot be prescribed in advance.
* `block_changes A B C D` gives the same bound on exceptional centers. Every starting half-row j within (log t)ᶜ of a retained center i shares one base string for each mask. After assigning the masked bits, one may additionally overwrite at most D blocks. A block of length w starting at level u must satisfy 2ʷ ≤ (log(2ᵘt))ᶜ. See also `one_template` for D arbitrary single-bit changes at an available nearby center with a spaced mask M. At every layer all half-rows within (log s)ᶜ of the current half-row are good. Edges in `strongZone` require both endpoints to belong to the respective consecutive intervals.
* Each good row retains at least s/(32(log s)²) central prime-pair labels in `labels`, losing at most a fraction 1/(log s)⁵. For every retained p and every allowed y = 4p+2e+2h−6 with 0 ≤ h ≤ 6 and either 3 ∣ m or y ≡ m mod 3, more than s/(4·10¹²(log s)⁴) distinct q survive in the next row. Here q, m−q and r are prime, q ≠ r, q+r = y, and m−r > 1 has at most two prime factors with multiplicity. Each such factor ℓ satisfies s < ℓ¹². From every retained initial label, `track` gives perpetual transfer with |q+r−4p−2e| ≤ 2 at each step.
* `all_intervals A B C D` gives such a center 2i within n/(log n)ᴬ of every sufficiently large even n, taking t = ⌊n/8⌋. The center may differ from n. `every_prefix` gives a restart inside every sufficiently deep descendant interval of any fixed half-row i∈[4t,5t) at a fixed scale t, without guaranteeing the preceding links. `sparse_fixed_tube` shows that abstract sparsity bounds allow an entire fixed ray and its power-sized neighborhood to be exceptional. It makes no such assertion about arithmetic exceptions. Pointwise coverage and primality of the fourth entry remain open.
