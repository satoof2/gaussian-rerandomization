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
| Thresholds and feasibility / 閾値と実行可能性 | [ContourImplicit](Rerandomization/ContourImplicit.lean) · [ContourBranch](Rerandomization/ContourBranch.lean) · [ContourFeasibility](Rerandomization/ContourFeasibility.lean) |
| Proposition 2, two thresholds / 命題2の二閾値部分 | [TwoThresholdEquivalence](Rerandomization/TwoThresholdEquivalence.lean) · `two_threshold_iff` |
| Section 4 / 第4節 | [EllipsoidProportionality](Rerandomization/EllipsoidProportionality.lean) · `formEvent_ae_iff` · [FiniteCounterexample](Rerandomization/FiniteCounterexample.lean) · `minima`, `bias` |

**Gaussian optimum.** For a centered Gaussian law in positive finite dimension with positive definite covariance, the theorem quantifies over Borel acceptance sets of probability p, with 0 < p < 1. It covers feasibility, attainment and uniqueness up to null sets. The corollary identifies the same minimizer for the centered loss. [CheckTheorem.lean](CheckTheorem.lean) expands the definitions and checks the implications.

**ガウスモデルの最適性。** 正定値共分散を持つ有限次元の中心ガウス分布と、確率 p の全ボレル採択集合を扱います。原点対称性を比較集合の仮定に加えず、実行可能性、最小値の達成、零集合の差を除く一意性を検証しています。平均を引いた共分散のトレースでも最適集合は共通です。

**Two thresholds.** [CheckMoments.lean](CheckMoments.lean) inspects conditional moments and first derivatives. For distinct block weights and at least two blocks, the first derivatives are continuous throughout the positive quadrant. The single-block case uses a chi-square CDF ratio at the kink. [Examples.lean](Examples.lean) checks the eigenvalue rays and the redundant-constraint regimes.

**二閾値。** 異なる重みが二つ以上ある場合は固有値に対応する半直線上も含めて一次偏微分の連続性を示します。重みが一つのときは折れ点でカイ二乗分布関数の比を用います。

**Contours.** For at least two distinct eigenvalues, the proofs construct a differentiable threshold pair at fixed acceptance probability. On the normalized interval for the threshold ratio, `branch_directions` proves that the first threshold decreases strictly and the loss increases strictly. The maximum variance ratio is continuous. Its monotonicity is not assumed.

**等確率曲線。** 固有値が二種類以上のとき、採択率を固定した等確率曲線上で二つの閾値が微分可能であることを示します。比の正規化区間では第1閾値は狭義減少、損失は狭義増加です。最大分散比については連続性を示し、単調性は仮定しません。

**Limits.** The general contour theorem `optimal_on_contour` takes regularity, continuity and feasibility as inputs. The Gaussian results above provide these ingredients separately. Section 4 coverage includes proportionality of ellipsoid weights, the two-threshold equivalence criterion and the four-unit counterexample. The ridge and weighted-sum cases of Proposition 2, numerical error in the Python implementation and performance on other populations are outside this release's formal claims.

**範囲の限界。** 等確率曲線の最適性に関する一般定理は、正則性・連続性・実行可能性を引数に取ります。ガウスモデルでの各条件の証明を個別に収録しています。第4節では楕円体の重みの比例条件、二閾値則の一致条件、4人の反例を検証しています。命題2のリッジ型と加重和の部分、Python の計算誤差、他の集団での統計的性能はこの版の形式検証範囲に含めていません。
