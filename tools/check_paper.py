"""Check both main manuscripts and their ten tables against the saved results."""
import hashlib
import re
from collections import Counter
from decimal import Decimal as D
from statistics import mean, stdev

from scipy.stats import t

import check_numerics as numerical

ROOT = numerical.ROOT
rows = numerical.rows


def interval(a, lo, hi):
    return f"{1e6*a:+.2f} [{1e6*lo:.2f}, {1e6*hi:.2f}]".replace("-", "−")


def finite_tables():
    calibration = {r["method"]: r for r in rows("calibration_sensitivity/summary.csv")}
    methods = ["gaussian", "threshold"] + [
        f"{name}_{m}" for name in ("floor", "joint", "sum") for m in (0, 5, 10)]
    first = []
    for method in methods:
        r = calibration[method]
        assert r["total"] == r["measured"] == "30"
        margin = method.split("_")[1] + "%" if "_" in method else "—"
        # Reconstruct the integer number accepted before rounding a percentage.
        f = D(round(6_000_000 * float(r["F_mean"]))) / 60_000
        first.append([margin, f"{f:.4f}", f"{D(r['V_mean']):.5f}", f"{D(r['L_mean']):.5f}",
                      r["joint"], r["joint95"]])

    averages = {(r["treated"], r["rule"], r["model"], r["estimator"], r["subset"]): r
                for r in rows("estimation/means.csv")}
    second = []
    for size, control in (("185", "260"), ("222", "222")):
        for rule in "random gaussian threshold refit joint mahalanobis euclidean".split():
            key = size, rule, "sphere", "diff"
            r = averages[key + ("all",)]
            assert r["repetitions"] == "5"
            passed = "—" if rule == "random" else averages[key + ("pass",)]["repetitions"] + "/5"
            second.append([f"{size}/{control}",
                           f"{100*D(r['F']):.4f}", f"{D(r['V']):.4f}", f"{D(r['L']):.4f}",
                           f"{1e6*float(r['mse']):.1f}", passed])

    pairs = {(r["treated"], r["subset"], r["model"]): r for r in rows("estimation/paired.csv")
             if (r["rule"], r["reference"], r["estimator"]) == ("refit", "joint", "diff")}
    third = []
    for size, subset in (("185", "all"), ("222", "all"), ("222", "pass")):
        row = ["185/260" if size == "185" else "222/222", pairs[size, subset, "sphere"]["repetitions"]]
        for model in ("sphere", "pc3"):
            r = pairs[size, subset, model]
            assert r["repetitions"] == row[1]
            row.append(interval(*(float(r[key]) for key in ("mse_difference", "lower", "upper"))))
        third.append(row)
    fourth = []
    for model in ("pc3", "weak", "nonlinear", "heterogeneous"):
        cols = [("diff", "mse"), ("fixed", "mse"), ("ols", "mse"), ("ols", "bias2"), ("ols", "variance")]
        fourth.append([f"{1e6*float(averages['185', 'refit', model, est, 'all'][key]):.2f}"
                       for est, key in cols])
    return first, second, third, fourth


def matched_table():
    # The original summary uses comparator minus ellipsoid. Pair raw repetitions
    # directly in the manuscript's sign convention, including all failed checks.
    raw = rows("matched_risk/results.csv")
    data = {(r["margin"], r["model"], r["family"], int(r["seed"])): r for r in raw
            if r["estimator"] == "diff" and r["model"] in ("sphere", "pc3", "pc6")}
    assert len(raw) == 9720 and len(data) == 810
    out = []
    for margin in ("0", "5", "10"):
        for comparator in ("joint", "sum"):
            row = [margin + "%"]
            for model in ("sphere", "pc3", "pc6"):
                delta = []
                for seed in range(903001, 903031):
                    a, b = (data[margin, model, family, seed] for family in ("floor", comparator))
                    delta.append(float(a["mse"]) - float(b["mse"]))
                avg = mean(delta)
                if model == "sphere":
                    radius = t.ppf(.975, 29) * stdev(delta) / 30**.5
                    assert avg + radius < 0 and avg - radius > -.01*(1/185 + 1/260)
                    row.append(interval(avg, avg-radius, avg+radius))
                else:
                    row.append(f"{1e6*avg:+.1f}".replace("-", "−"))
            out.append(row)
    return out


# Digests of the mathematical sections in the distributed manuscripts.
THEORY_SHA256 = {
    "ja": "8e0ed5019dd2b490ef990b444eae50194c7626890266c045fd3673604e56a813",
    "en": "d9d00a27009b5358c484d38f770a9bb7606b630364992fa02ae4218b2ef11b1a",
}


def check(lang, expected):
    text = (ROOT / "paper" / lang / "main.md").read_text()
    theory = text.split("\n## 2. ", 1)[1].split("\n## 5. ", 1)[0]
    assert hashlib.sha256(theory.encode()).hexdigest() == THEORY_SHA256[lang], lang
    assert re.findall(r"\\tag\{(\d+)\}", text) == list("12345678")
    assert re.findall(r"^## (\d+)\.", text, re.M) == list("1234567")
    assert re.findall(r"^\*\*(?:Table |表)(\d\.\d)", text, re.M) == [
        f"{section}.{i}" for section in (5, 6) for i in range(1, 6)]
    assert re.findall(r"^\*\*(?:Figure |図)(\d\.\d)", text, re.M) == ["5.1"]
    assert text.count("(../../experiments/comparison/curves.svg)") == 1
    assert (ROOT / "experiments/comparison/curves.svg").is_file()
    tables = re.findall(r"(?:^\|.*\n)+", text, re.M)
    assert len(tables) == 10
    for i, (table, target, label) in enumerate(zip(tables[5:], expected, (0, 1, 1, 0, 1)), 1):
        actual = [[s.strip() for j, s in enumerate(line.strip("|").split("|")) if j != label]
                  for line in table.splitlines()[2:]]
        assert actual == target, (lang, i, actual, target)
    body, refs = text.split("\n[1] ", 1)
    assert set(re.findall(r" \[(\d+)(?:, |\])", body)) == set("12345678")
    assert re.findall(r"^\[(\d+)\]", refs, re.M) == list("2345678")
    return text, refs


def main():
    numerical.main()
    expected = [*finite_tables(), matched_table()]
    (ja, ja_refs), (en, en_refs) = [check(lang, expected) for lang in ("ja", "en")]
    assert ja_refs == en_refs
    displays = re.findall(r"\$\$(.*?)\$\$", ja, re.S)
    assert len(displays) == 22 and displays == re.findall(r"\$\$(.*?)\$\$", en, re.S)
    for pattern in (r"(?<!\$)\$[^\n$]+\$(?!\$)", r"\d+\.\d+", r"^### (\d\.\d) "):
        assert Counter(re.findall(pattern, ja, re.M)) == Counter(re.findall(pattern, en, re.M)), pattern
    print("OK: both manuscripts, frozen Sections 2–4, 22 displays, 10 tables, 1 figure, 8 references")


if __name__ == "__main__":
    main()
