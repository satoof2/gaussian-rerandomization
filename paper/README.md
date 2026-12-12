# Paper and reproduction / 論文と再現手順

| Language | Manuscript | PDF |
|---|---|---|
| English | [Markdown](en/main.md) | [18 pages](en/main.pdf) |
| 日本語 | [Markdown](ja/main.md) | [16ページ](ja/main.pdf) |

## Verify the published numbers / 掲載値を検算する

From the repository root, use Python 3.15.2 and Git. The [requirements](../requirements.txt) pin the numerical libraries and [HGM solver](https://github.com/satoof2/hgm-gaussian-quadratic-forms/tree/9cf405692e452a7d87e93057b4a89cb70006c1c6). The first three checks use the saved outputs. No new allocations are drawn.

リポジトリのルートで実行します。日英の数式、全10表、図と文献の参照、§6.2・§6.6 の追加集計を検算し、処置効果の推定実験の保存値を照合します。個票データの取得や割付の再生成は不要です。

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python tools/check_paper.py
.venv/bin/python tools/check_supplement.py
.venv/bin/python -m experiments.estimation.verify
```

[check_paper.py](../tools/check_paper.py) compares the text of Sections 2–4 with the release digests and uses [check_numerics.py](../tools/check_numerics.py) to reconstruct Section 5. The scripts check numerical consistency. For the mathematical statements and their assumptions, see [Lean verification](../lean/README.md).

§2–4 の本文は公開版のハッシュと照合します。数学的な主張の検証範囲は [Lean の説明](../lean/README.md)をご覧ください。

## Regression tests and replay / 回帰試験と再計算

The full tests use the 445 observations in [jtrain2](https://rdrr.io/cran/wooldridge/man/jtrain2.html), distributed by [Rdatasets](https://vincentarelbundock.github.io/Rdatasets/doc/wooldridge/jtrain2.html). Download the exact CSV below. The audit manifest covers the input, code, experimental protocols and saved results for the additional comparisons.

全テストでは jtrain2 の445人分を使用します。個票は次のコマンドで取得します。追加比較の入力、実装、実験計画、集計値と合わせて SHA-256 を確認してください。保存結果を書き換える再実験より先に実行します。

```sh
mkdir -p data/raw
curl -fsSL https://vincentarelbundock.github.io/Rdatasets/csv/wooldridge/jtrain2.csv -o data/raw/jtrain2.csv
shasum -a 256 -c experiments/empirical_audit/SHA256SUMS
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
.venv/bin/python -m unittest discover -s tests
.venv/bin/python -B experiments/empirical_audit/check.py
.venv/bin/python -B experiments/empirical_audit/replay.py
.venv/bin/python -B experiments/empirical_audit/observed/check.py
```

The replay checks reproduce selected seeds, including 903001, 904001 and 104001. Some comparisons require bit-for-bit agreement. A different BLAS library or processor may change the last digits. The full [experiment guide](../experiments/README.md) lists the seeds, inputs and order of execution.

再計算では代表の乱数種を検査します。完全一致を要求する箇所があり、CPU や BLAS の違いで末尾の丸めが変わると停止します。全反復の条件と実行順序は[実験一覧](../experiments/README.md)にまとめました。

## Build the PDFs / PDF の生成

Use Node.js 20, npm, Chrome or Chromium, and Japanese fonts such as Hiragino or Noto CJK. Set `CHROME_PATH` if the browser is installed elsewhere. The build embeds Figure 5.1 and checks for 10 tables, one figure and 22 displayed equations in each language.

Node.js 20、npm、Chrome または Chromium、日本語フォントを用意します。ブラウザの実行ファイルは `CHROME_PATH` で指定できます。次のコマンドは日英両方の PDF を上書きします。

```sh
(cd paper && npm ci --ignore-scripts && npm run build)
```
