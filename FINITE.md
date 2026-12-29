# 有限计算 / Finite verification

对 $262144\le n\le1048574$ 中每个偶数、$e=0,1$ 及每个整数 $n\le4p\le 3n$，本次计算均找到 $m=2n+2e$ 的两个不同标签 $q,r$，其中 $m\le4q\le3m$、四项 $q,m-q,r,m-r$ 都是素数、$|q+r-4p-2e|\le2$。这里未要求 $p$ 或 $n-p$ 是素数。也没有强制四个输出两两不同或 $r$ 居中。整个区间由程序穷举，只有 [FiniteCases](source/FiniteCases.lean) 中逐项写出的有限结论经过 Lean 核验。无论哪种计算均未覆盖全部充分大的行。

For every even integer $262144\le n\le1048574$, both bits and every central integer $p$, the [C scan](check_centers.c) found two distinct Goldbach labels at row $m=2n+2e$ with the first central and error at most two. Parent primality is unnecessary in this finite test. Pairwise distinctness of all four entries and centrality of the second label are not required. This full scan is computational evidence. The separate [Lean log](verified/FiniteCases.log) concerns only the finite statements in that module.

## 算法 / Method

* 只需扫描 $p\le n/2$。同时反射 $p,q,r$ 到 $n-p,m-q,m-r$ 保持距离和中央条件。$m>4$ 为偶数，标签都是奇数。写 $h=n+e$，$q=2i+1$，$r=2j+1$，补标签下标为 $h-1-i$。在有序标签表中检查 $|i+j-(2p+e-1)|\le1$。
* The odd-index table intersects sieve bits with their reflection. The first pass tests up to 128 central labels in parallel across positions, restoring whole words if a diagonal hit might contribute. The fallback tests every unconfirmed target individually with $i\ne j$. No primality approximations or random tests are used.
* [48 个区块](centers.log)合计 128,849,412,096 个反射前半区位置，其中 1,299,122,543 个走逐点核对，未命中 0 个。[独立 Python 核对](direct_centers.py)按原整数下标重建标签，将每个 $q$ 自身从可选 $r$ 中移除，并在左右两半直接检验。见[57 个抽样行和结果](direct_centers.log)。
* Independent Python implementation with a separate prime sieve and uncompressed integer indices checked both halves directly on 57 predetermined rows, 35,904,042 positions including the two branches. It did not use the reflection shortcut.

## 复现 / Run

Use a scratch copy. The C source needs GCC or Clang with 64-bit unsigned long long and the count-trailing-zeros builtin. Python needs only its standard library. The optional last argument of the block runner is the worker count.

```sh
cc -std=c11 -O3 -march=native check_centers.c -o check_centers
python -B run_centers.py 4
python -B direct_centers.py
```

Windows with the Lean toolchain's Clang and bundled linker can use this build command.

```powershell
& (elan which clang) -std=c11 -O3 -march=native -DMINIMAL_CRT -fuse-ld=lld check_centers.c -o check_centers.exe
```
