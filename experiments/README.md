# Experiments / 実験一覧

Start with [setup and verification](../paper/README.md). Run commands from the repository root in the activated environment. Use a separate checkout for full reruns because several commands replace the distributed results. Runtime measurements depend on the machine.

[環境構築と検算](../paper/README.md)の後、ルートで実行します。一部のコマンドは保存値を上書きするので、全反復を再計算する場合は作業用の複製を使ってください。所要時間は環境に依存します。

```sh
source .venv/bin/activate
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
```

## Gaussian model / ガウスモデル

| Paper / 論文 | Calculation / 計算 | Output / 出力 |
|---|---|---|
| §§2–4 | [Rational checks / 有理数の検算](proof_audit/check.py) · [Asymmetry / 非対称な場合](asymmetry_audit/check.py) | [Bounds](proof_audit/results.txt) · [Counterexamples](asymmetry_audit/results.txt) |
| §5.1 | [Ellipsoid / 楕円体](floor_solver/solve.py) · [Two thresholds / 二閾値](joint_solver/search.py) | [Calibration](floor_solver/results.jsonl) · [Search](joint_solver/results.txt) |
| §5.2 | [Interval bounds / 区間評価](floor_check/check.py) · [Two-threshold bounds](solver/certificate.py) · [Family minima](family_optima/run.py) | [Ellipsoid](floor_check/results.csv) · [Two thresholds](solver/results.txt) · [Other families](family_optima/bounds.json) |
| Fig. 5.1 | [Candidates / 候補](comparison/run.py) · [Plot / 作図](comparison/plot.py) | [Feasible rules](comparison/feasible.csv) · [Curves](comparison/curves.svg) |
| §5.3 | [Spectra / 固有値構成](spectra/inputs.json) · [Local sign checks / 導関数の符号](spectra_followup/local.md) | [Primary](spectra/rows.csv) · [Follow-up](spectra_followup/rows.csv) |
| §5.4 | [Equal-probability contours / 等確率曲線](transport/README.md) | [Timings](transport/results.txt) |

The two-threshold calculation follows the joint probability of two quadratic forms. The optimal ellipsoid uses one quadratic form at each floor value. The [example](example.py) computes a floating-point boundary, then checks a candidate slightly farther inside the constraint. Its certificate uses the exact probability quantile for the chosen weights.

二閾値では二次形式の同時確率を計算し、最適楕円体では重みの下限を動かしながら単一の二次形式を校正します。[実行例](example.py)は倍精度の境界解と、制約に余裕を持つ候補を比較します。区間評価は表示用に丸める前の係数に対する厳密な分位点を対象とします。

```sh
python -m experiments.example
python -m experiments.proof_audit.check
python -m experiments.asymmetry_audit.check
python -m experiments.floor_check.check
python -m experiments.solver.report
python -m experiments.comparison.run
python -m experiments.comparison.plot
python -m experiments.family_optima.run
python -m experiments.spectra.run
python -m experiments.spectra.report
for step in baseline floor joint report local; do python -m experiments.spectra_followup.$step; done
python -m experiments.transport.benchmark
```

## Finite population / 有限集団

| Section | Design / 設計 | Saved output / 保存値 |
|---|---|---|
| §6.2 | [30 calibrations / 校正30反復](calibration_sensitivity/plan.md) · [64 additional calibrations / 追加64反復](variance_pass/plan.md) | [Means](calibration_sensitivity/summary.csv) · [Paired rates](variance_pass/paired.csv) |
| §§6.3–6.4 | [Synthetic outcomes / 合成潜在結果](estimation/run.py) · [Common directions / 共通方向](estimation/common.md) | [Means](estimation/means.csv) · [Paired contrasts](estimation/paired.csv) |
| §6.5 | [Matched assignments / 共通の割付](matched_risk/plan.md) | [Results](matched_risk/results.csv) |
| §6.6 | [Zero effect / 効果ゼロ](observed_placebo/plan.md) · [Imputation / 補完](observed_effect/plan.md) | [Placebo](observed_placebo/paired.csv) · [Sensitivity](observed_effect/means.csv) |

Use the original saved calibration records first. The analysis of matched assignments checks their exact digest, including timing fields. Recomputing them changes that digest. The five-repetition study also uses [saved pilot calibrations](finite_floor/results.jsonl). In the matched summaries a difference is comparator minus ellipsoid. Table 6.5 reverses the sign.

共通割付の再解析は所要時間を含む校正記録のハッシュを検査するため、校正の再実行より先に行います。5反復の実験では保存された予備校正も使います。共通割付の集計は「比較方式 − 楕円体」、論文の表6.5は「楕円体 − 比較方式」です。

```sh
python -m experiments.matched_risk.run
python -m experiments.matched_risk.summary
python -m experiments.observed_effect.run
python -m experiments.estimation.run
python -m experiments.estimation.summary
python -m experiments.estimation.common
python -m experiments.observed_placebo.design
python -m experiments.observed_placebo.run
python -m experiments.observed_placebo.summary
python -m experiments.risk_decomposition.run
python -m experiments.variance_pass.run
python -m experiments.variance_pass.summary
python -m experiments.calibration_sensitivity.run
python -m experiments.calibration_sensitivity.summarize
```

### Random streams / 乱数列

| Seeds | Use / 用途 |
|---|---|
| 903001–903030 | [seed,1] calibration, [seed,2] primary A, [seed,3] secondary B, [seed,4] resampling. Table 6.5 reuses A. |
| 904001–904064 | [seed,1–5] calibration, evaluations A and C, bootstrap for A and C. |
| 20261212–20261216 | [seed,1] and seed for 185/260, [seed,11] and [seed,12] for 222/222. |
| 104001–104030 | [seed,1] and [seed,2] for the zero-effect experiment. |

The distributed protocols use descriptive names. The plan hashes in the saved records, the linked calibration and rule hashes, and the audit manifest refer to the files in this release. Numerical observations and random seeds are unchanged.

公開版の実験計画では各実験を内容で表記しています。保存記録内の計画・校正・規則のハッシュと検算用一覧は公開ファイルに合わせています。数値と乱数種は変更していません。
