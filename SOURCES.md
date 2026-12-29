# 来源、许可与方法边界 / Sources, licenses and scope

* 题目参见 [哥德巴赫研究台 L-goldbach-gn11-central-barycenter](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-gn11-central-barycenter)。本仓库用本地定义写出数学命题。可复验的定理和未证明的目标分别列在 [索引](INDEX.md)。
* The numerical cutoffs, quantifiers and local branches used for the research question are recorded in [TwoPrimes](source/TwoPrimes.lean). The problem is attributed to the linked desk. This is an independent research record. It has no official validation status.
* The analytic number theory sources derive from [lixiang90/AnalyticNumberTheory-Lean](https://github.com/lixiang90/AnalyticNumberTheory-Lean). The comparison baseline is the [migrated tree at 7c91a6c](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/7c91a6ce63acb0eaca4d9473a2e7e7bb1c83b599/lean/Migrated/lixiang90/AnalyticNumberTheory-Lean). See the bundled [Apache License 2.0](source/antsrc/LICENSE) and file notices. Copyright 2026 AnalyticNumberTheory-Lean contributors. License file SHA-256 is `395a8d9153660bc596e312a65657adc0c969bc00916a591d209991758f57f127`.
* All 44 files in [source/AnalyticNumberTheory](source/AnalyticNumberTheory/) carry the adaptation notice. Apart from that line, outer whitespace, line endings and encoding markers, 36 files match the checked baseline. Eight have additional changes in imports, proofs or strict lint compatibility for Lean 4.36. They are listed below. Copyright notices in Gamma/Basic and Gamma/InfiniteProducts are preserved.
* [Window](source/Window.lean) adapts binary major arcs, singular integrals and a mean bound to the window N < n ≤ 2N with cutoff N, drawing on GoldbachBinaryMajorArcs and GoldbachBinaryMean. [TwoPrimes](source/TwoPrimes.lean) uses a prime-power estimate adapted from GoldbachBinaryPrimePowers. Retain applicable notices and the Apache License with those adaptations. The external toolchain and Mathlib are fetched separately. They retain their own licenses.
* 这里保留第三方许可与修改说明。其余新写材料没有另行授予统一开源许可。公开阅读、核验和引用与取得再分发授权有别。The third-party licenses apply to their respective material. No new blanket license is granted for the remaining contributions. When quoting a theorem, include its exact module, name, commit and relevant sources.
* AI systems assisted mathematical exploration, implementation, testing and documentation. Formal checks cover the Lean statements and associated hypotheses. They give no independent evidence of publication priority.

## Modified modules within the analytical library

```text
AdditiveNumberTheory/GoldbachAsymptotic.lean
AdditiveNumberTheory/GoldbachBinarySeries.lean
AnalyticTools/QuadraticEulerFactors.lean
AnalyticTools/Summation/Abel.lean
DirichletLFunctions/FunctionalEquation.lean
DirichletLFunctions/ZeroFreeRegion.lean
DirichletSeries/HalfIntegerPerron.lean
PrimeDistribution/SiegelWalfisz.lean
```

## Background and limitations

The definitions, printed proof dependencies and logs are authoritative for this archive. The references below provide context. No unformalized conjectural estimate from a paper is used as a Lean axiom.

* [T. Tao on parity in sieve theory](https://terrytao.wordpress.com/2007/06/05/open-question-the-parity-problem-in-sieve-theory/) and [bounded-error Goldbach](https://terrytao.wordpress.com/2014/07/09/the-parity-problem-obstruction-for-the-binary-goldbach-problem-with-bounded-error/). A strict signed deficit at each target would require additional arithmetic information. The [collision tests](PARITY.md) state the remaining assumptions explicitly.
* [Green and Tao, Linear equations in primes](https://annals.math.princeton.edu/2010/171-3/p08) and [Tao and Teräväinen, Quantitative bounds for Gowers uniformity of the Möbius and von Mangoldt functions](https://ems.press/journals/jems/articles/13625437). For a prescribed row and label the remaining four forms in a single variable have proportional linear parts. Multi-variable averaging does not automatically yield a pointwise estimate there.
* [Synthetic arithmetic cohomology I](https://github.com/openai/math/tree/main/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026) and [Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026) were considered separately. We found no implication in these sources giving the required uniform additive shifted sign inequality. The trace formula for prime-power terms and tensor rank estimates alone do not supply it. Neither preprint is a proof dependency here.


## Additional mathematical sources

[Quantitative](source/Quantitative.lean) combines the local interval and threefold Cauchy arguments with the needed binary window estimates. The latter retain the same AnalyticNumberTheory-Lean notices as Window. Unused declarations were omitted and the local namespaces PairWindow and BoxSifting distinguish these estimates from other modules. The notes [TRANSFER](TRANSFER.md) and [SHORT-BOXES](SHORT-BOXES.md) identify the external premise from [Joni Teräväinen, arXiv:2610.03707v2, Theorem 1.1](https://arxiv.org/abs/2610.03707v2). No paper PDF is bundled. [CORRELATION](CORRELATION.md) details the Fourier reductions. The statements of these conditional results retain the corresponding mathematical inputs.

The row arguments are recorded in [DUAL](DUAL.md), [ROW8](ROW8.md), [ROW9](ROW9.md) and [BOOST](BOOST.md). In the consolidated distribution, the overlap dependencies in FourForms, FourTest, FourCells and FullRows refer to JointOverlap. The accompanying sample scripts are arithmetic sanity checks only.
