# Optimal Rerandomization under a Maximum Variance Ratio Constraint in the Gaussian Model

**ガウスモデルにおける最大分散比制約下の最適再ランダム化**

**Author / 著者**　[satoof2](https://github.com/satoof2)

[English paper](paper/en/main.pdf) · [日本語論文](paper/ja/main.pdf) · [Reproduction / 再現手順](paper/README.md) · [Lean proofs / 形式証明](lean/README.md)

## Which assignments should we accept?

In a randomized experiment, we can draw assignments repeatedly and keep only those with good covariate balance. Suppose we can accept 1% of assignments. If we do not know which combination of covariates best predicts the outcome, how can we reduce the average imbalance while limiting the variance of **every** linear contrast?

Under a centered Gaussian model, we minimize the expected squared distance between the group means at a fixed acceptance probability. We cap each contrast's variance after acceptance relative to its variance before acceptance. Whenever feasible, the optimal acceptance region is an ellipsoid, unique up to Gaussian null sets.

To construct it, whiten the mean difference in the eigenbasis of its covariance. For an eigenvalue λ, weight the squared coordinates by **max(λ, c)**. Choose the floor c to meet the variance cap, then accept scores below the prescribed probability quantile, including the boundary. As the cap tightens, the rule moves from a Euclidean ball to a Mahalanobis ball. A tighter cap than the latter achieves is infeasible.

## どの割付を採択するか

無作為化実験で群間の共変量の偏りを減らすため、割付を引き直し、条件を満たすものだけを採択します。たとえば割付全体の1%を採択できるとします。どの共変量の組み合わせが転帰をよく予測するか分からないとき、あらゆる方向の分散を抑えながら、平均的な偏りをどこまで小さくできるでしょうか。

本研究は、群間の平均差が中心ガウス分布に従うモデルで、採択前に対する採択後の分散比に全方向共通の上限を設け、群間の平均二乗距離を最小化します。実行可能なら、最適な採択領域は零集合の差を除いて一意の楕円体です。

共分散の固有基底で平均差を白色化し、各座標の二乗に **max(λ, c)** の重みを付けます。λ は対応する固有値です。分散上限に合わせて下限 c を調整し、重み付き二乗和が指定した採択率の分位点以下なら採択します。制約を厳しくすると、ユークリッド球からマハラノビス球に移ります。マハラノビス球の分散比を下回る上限は達成できません。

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
