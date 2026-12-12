# Lean verification / Lean による形式検証

[English paper](../paper/en/main.md) · [日本語論文](../paper/ja/main.md) · [Modules / モジュール](Rerandomization.lean)

## Build and check / ビルドと検査

Install Lean with elan and run the following from the repository root. [lean-toolchain](lean-toolchain) selects Lean 4.36.0. [lake-manifest.json](lake-manifest.json) pins mathlib and its transitive dependencies. The first build requires network access. The cache step downloads precompiled mathlib files.

elan と Git を用意し、リポジトリのルートから実行します。初回は依存パッケージとビルド済みの mathlib を取得します。

```sh
cd lean
lake exe cache get
lake build
lake env lean Check.lean
lake env lean CheckAxioms.lean
lake env lean CheckTheorem.lean
lake env lean CheckMoments.lean
lake env lean Examples.lean
```

[Check.lean](Check.lean) prints selected declaration types and axiom dependencies. [CheckAxioms.lean](CheckAxioms.lean) examines all declarations in the imported project modules, including generated auxiliaries. It fails on any axiom outside `propext`, `Classical.choice`, and `Quot.sound`. These checks apply to mathematical statements in Lean. Assumptions in a theorem's type must be read separately.

公理検査は補助宣言も含む全モジュールを対象にし、許容した3公理以外への依存があれば失敗します。定理の引数として置いた数学的仮定は型を展開して確認します。

## Results / 検証範囲

| Result / 対象 | Entry points / 確認する宣言 |
|---|---|
| Theorem 1 / 定理1 | [OriginalMain](Rerandomization/OriginalMain.lean) · `original_main_theorem` |
| Corollary 1 and (7) / 系1と式 (7) | [OriginalMain](Rerandomization/OriginalMain.lean) · `original_trace_corollary` |
| Whitening / 白色化 | [SpectralMap](Rerandomization/SpectralMap.lean) · [GaussianMap](Rerandomization/GaussianMap.lean) · [OriginalMoments](Rerandomization/OriginalMoments.lean) |
| Two-threshold moments / 二閾値の分散復元 | [JointVariance](Rerandomization/JointVariance.lean) · `joint_variance`, `one_variance` |
| Contour / 等確率曲線 | [ContourQuantile](Rerandomization/ContourQuantile.lean) · [JointDifferential](Rerandomization/JointDifferential.lean) · [ContourSigns](Rerandomization/ContourSigns.lean) · [Contour](Rerandomization/Contour.lean) |
| Section 4 / 第4節 | [EllipsoidProportionality](Rerandomization/EllipsoidProportionality.lean) · `formEvent_ae_iff` · [FiniteCounterexample](Rerandomization/FiniteCounterexample.lean) · `minima`, `bias` |

**Gaussian optimum.** For a centered Gaussian law in positive finite dimension with positive definite covariance, the theorem quantifies over Borel acceptance sets of probability p, with 0 < p < 1. It covers feasibility, attainment and uniqueness up to null sets. The corollary identifies the same minimizer for the centered loss. [CheckTheorem.lean](CheckTheorem.lean) expands the definitions and checks the implications.

**ガウスモデルの最適性。** 正定値共分散を持つ有限次元の中心ガウス分布と、確率 p の全ボレル採択集合を扱います。原点対称性を比較集合の仮定に加えず、実行可能性、最小値の達成、零集合の差を除く一意性を検証しています。平均を引いた共分散のトレースでも最適集合は共通です。

**Two thresholds.** [CheckMoments.lean](CheckMoments.lean) inspects conditional moments and first derivatives. For distinct block weights and at least two blocks, the first derivatives are continuous throughout the positive quadrant. The single-block case uses a chi-square CDF ratio at the kink. [Examples.lean](Examples.lean) checks the eigenvalue rays and the redundant-constraint regimes.

**二閾値。** 異なる重みが二つ以上ある場合は固有値に対応する半直線上も含めて一次偏微分の連続性を示します。重みが一つのときは折れ点でカイ二乗分布関数の比を用います。

**Limits.** The contour optimality theorem in this release is conditional. It takes a differentiable branch, regularity, continuity and feasibility as inputs. The release includes the proportionality criterion for ellipsoids and the four-unit counterexample, but only part of Proposition 2. Numerical error bounds for the Python implementation and statistical performance on other populations are outside the proof.

**範囲の限界。** 等確率曲線の最適性定理には枝の微分可能性、正則性、連続性、実行可能性の仮定が残ります。第4節では楕円体が一致する比例条件と4人の反例を検証し、命題2の形式化は一部に限られます。Python の計算誤差や他の集団での統計的性能は形式検証の対象外です。
