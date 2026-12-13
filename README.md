# Optimal Rerandomization under a Maximum Variance Ratio Constraint in the Gaussian Model

**ガウスモデルにおける最大分散比制約下の最適再ランダム化**

[English paper](paper/en/main.pdf) · [日本語論文](paper/ja/main.pdf) · [Reproduction / 再現手順](paper/README.md) · [Lean proofs / 形式証明](lean/README.md)

## Which assignments should we accept?

In a randomized experiment, we can draw assignments repeatedly and keep only those with good covariate balance. Suppose we can accept 1% of assignments. If we do not know which combination of covariates best predicts the outcome, how can we reduce the average imbalance while limiting the variance of **every** linear contrast?

Imagine a job training trial with two baseline measurements, earnings in each of the previous two years. If the two are highly correlated, groups can differ substantially in average earnings but usually differ little in earnings growth. A rule that minimizes total squared imbalance can therefore do little to reduce the variance of the growth contrast relative to complete randomization. Yet growth might be the better predictor of earnings after training.

### Main theorem (Theorem 1, §2)

**Among all measurable acceptance regions, a single ellipsoid minimizes expected squared imbalance whenever the constraints are feasible.** The result assumes a centered Gaussian mean difference with positive definite covariance, a fixed acceptance probability and a common cap on the variance ratio of every linear contrast. The optimizer is unique up to Gaussian null sets.

Whiten the mean difference in the covariance eigenbasis. Weight each squared coordinate by **max(λ, c)**, where λ is its eigenvalue, and accept scores at or below the target quantile. A loose cap gives the Euclidean ball. Tightening the cap raises the weight floor c until the rule becomes the Mahalanobis ball. Its variance ratio is the smallest feasible cap.

### Main results

- **When can existing rules attain the optimum?** For a cap strictly between the two balls’ maximum variance ratios, ridge and weighted-sum rules can each attain the optimum with two distinct eigenvalues. With three or more, neither can. The two-threshold rule cannot attain an interior optimum (Proposition 2, §4).
- **How large is the gap?** At 1% acceptance and a cap of 0.18 in the six-dimensional example, the best feasible losses exceed the optimum by **4.19% for two thresholds, 4.32% for the weighted sum and 18.88% for ridge**. Table 5.2 bounds the minima over the full parameter ranges.
- **What carries over to treatment effects?** In the finite-population study, the ranking by estimation error changed with the predictive direction (§6). The Gaussian result gives no uniform ranking for treatment effect estimation.

## どの割付を採択するか

無作為化実験で群間の共変量の偏りを減らすため、割付を引き直し、条件を満たすものだけを採択します。たとえば割付全体の1%を採択できるとします。どの共変量の組み合わせが転帰をよく予測するか分からないとき、あらゆる方向の分散を抑えながら、平均的な偏りをどこまで小さくできるでしょうか。

職業訓練の効果を調べる実験で、参加者の前年と前々年の所得を使って割付を決めるとします。両年の所得の相関が高いと、無作為に分けた二群の間で、所得水準には差が生じやすく、所得の前年差には差が生じにくくなります。群間差の二乗和を小さくするだけでは、もともとばらつきの小さい前年差について、群間差の分散がほとんど減らないことがあります。ところが、訓練後の所得をよく予測するのは、この前年差かもしれません。

### 主定理（第2節・定理1）

**制約を満たす採択領域が存在すれば、すべての可測採択領域の中で、群間の平均二乗距離を最小にするのは一意の楕円体です。** 群間平均差は正定値の共分散を持つ中心ガウス分布に従うと仮定し、採択率を固定して、あらゆる線形結合の採択前後の分散比に共通の上限を課します。一意性は確率ゼロの集合の違いを除いて成り立ちます。

共分散の固有基底で平均差を白色化し、各座標の二乗に **max(λ, c)** の重みを付けます。λ は対応する固有値です。重み付き二乗和が指定した採択率の分位点以下なら採択します。制約が緩いときはユークリッド球が最適です。上限を厳しくすると重みの下限 c が上がり、最後にマハラノビス球になります。その分散比が達成可能な最小の上限です。

### 主結果

- **既存の採択則でも最適になるか。** 上限が両球の最大分散比の間にある場合、相異なる固有値が2個ならリッジ型と加重和はそれぞれ最適則を再現できます。3個以上ではどちらも再現できません。二閾値則はこの範囲では常に最適則と異なります（第4節・命題2）。
- **損失にどれだけ差が出るか。** 採択率1%、上限0.18の6次元例で、制約を満たす範囲で各方式の係数を最適化しても、最小損失は最適楕円体より **二閾値で4.19%、加重和で4.32%、リッジ型で18.88%** 大きくなりました。表5.2でパラメータ全域にわたる最小値を区間で保証しています。
- **処置効果の推定にも有利か。** 有限集団の実験では、転帰を予測する方向によって推定誤差の順位が変わりました。ガウスモデルでの最適性から、処置効果の推定精度に一律の優劣はつきません（第6節）。

## How this relates to earlier work / 先行研究との関係

| Study / 研究 | Design question / 設計上の問い |
|---|---|
| [Morgan & Rubin (2012)](https://arxiv.org/abs/1207.5625) | How much does a Mahalanobis ball reduce variance across directions? / マハラノビス球で各方向の分散は一律にどれだけ減るか。 |
| [Branson & Shao (2021)](https://stephaneshao.github.io/pdf/RR_published.pdf) | How can ridge regularization adjust the balance criterion for correlated covariates? / 共変量間の相関が強いとき、リッジ正則化でバランス指標をどう調整できるか。 |
| [Schindl & Branson (2026)](https://arxiv.org/abs/2403.12815v3) | How does the choice of quadratic form affect balance and estimation precision? / 二次形式の選択がバランスと推定精度にどう影響するか。 |
| **This study / 本研究** | At a fixed acceptance rate and variance cap, which measurable acceptance set minimizes mean squared imbalance? / 採択率と分散比の上限を指定すると、どの可測採択集合が平均二乗不均衡を最小にするか。 |

The experimenter specifies how much variance may remain in any direction. The theorem determines the weights and shows that even an asymmetric acceptance region cannot improve the Gaussian optimum. The cap applies to the distribution of accepted assignments, so individual assignments can still have large imbalances.

実験者が「どの方向でも分散を元の何割までに抑えたいか」を決めると、定理から重みが決まります。ガウスモデルでは非対称な採択領域まで許しても最適値は改善しません。上限は採択された割付全体での分散に課すため、個々の割付では大きな偏りが残ることがあります。

## Six-dimensional example / 6次元の例

[Table 5.1](paper/en/main.md) · [表5.1](paper/ja/main.md) · [CSV](experiments/comparison/feasible.csv)

The eigenvalues are 0.1, 0.5 and 2.4, each repeated twice. The shaded region meets the variance cap. Lower loss is better.

固有値は 0.1、0.5、2.4 で各2重です。採択率は1%、最大分散比の上限は0.18です。図の緑色の範囲で、縦軸の損失が小さいほど平均的な偏りが小さくなります。

![Loss and maximum variance ratio at 1% acceptance / 採択率1%での損失と最大分散比](experiments/comparison/curves.svg)

| Rule / 採択則 | Loss / 損失 | Excess / 超過率 |
|---|---:|---:|
| Ellipsoid / 下限付き楕円体 | 0.406956 | 0.00% |
| Two thresholds / 二閾値 | 0.423990 | 4.19% |
| Weighted sum / 加重和 | 0.424530 | 4.32% |
| Ridge / リッジ型 | 0.483775 | 18.88% |
| Mahalanobis / マハラノビス球 | 0.639289 | 57.09% |

The Mahalanobis rule retains 10.65% of the original variance in every direction. With an 18% cap, the optimal rule can retain 18% in the lowest-variance eigenspace and just 4.09% in the highest. Reducing variance where the original spread is largest brings the loss down from 0.6393 to 0.4070.

マハラノビス球では全方向で元の分散の 10.65% が残ります。上限を 18% とすると、最適則では最小固有値の方向で 18% を残す一方、最大固有値の方向では 4.09% まで抑えます。もとのばらつきが大きい方向を重点的に抑えることで、損失は 0.6393 から 0.4070 に下がります。

These are fixed feasible candidates for one spectrum. The 4.19% difference concerns Gaussian imbalance loss. In the finite-population experiments, the direction of the estimation error comparison varied with the outcome model.

表は一つの固有値構成での実行可能な候補を比較しています。4.19% はガウスモデルでの不均衡の損失差です。有限集団での処置効果の推定誤差は、転帰のモデルによって優劣が変わりました。

## Run the example / 実行例

Run from the repository root with Python 3.15.2 and Git. The example and table checks use no external data files.

Python 3.15.2 と Git を使い、リポジトリのルートで実行します。この例と表の検算には個票データは不要です。

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -m experiments.example
.venv/bin/python tools/check_paper.py
.venv/bin/python tools/check_supplement.py
```

The example reports the floating-point boundary and a candidate with slack. A boundary marked `pending` is within the numerical tolerance. See [the experiments](experiments/README.md) for the saved certificates, finite-population inputs and the [holonomic gradient method](experiments/transport/README.md) used to trace equal-probability contours for the two-threshold comparison.

実行例では倍精度の境界解と、制約に余裕を持たせた候補を表示します。`pending` は境界との差が数値許容幅内で、実行可能性の判定を保留したことを示します。[実験一覧](experiments/README.md)から区間評価、有限集団の入力、二閾値比較の等確率曲線を追跡する[ホロノミック勾配法](experiments/transport/README.md)を確認できます。
