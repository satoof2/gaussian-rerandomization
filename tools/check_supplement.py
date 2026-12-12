"""Check the added prose against the summaries audited by empirical_audit."""
import csv
import re
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to enable the checks")

root = Path(__file__).resolve().parents[1]


def rows(name, **keys):
    with (root / "experiments" / name).open(newline="") as stream:
        return [r for r in csv.DictReader(stream) if all(r[k] == v for k, v in keys.items())]


def interval(r, keys, scale=1):
    a, b, c = (scale * float(r[k]) for k in keys)
    return f"{a:+.2f} [{b:.2f}, {c:.2f}]".replace("-", "−")


methods = ("floor", "joint", "sum")
vp = {r["family"]: r for r in rows("variance_pass/summary.csv", group="new_A", margin="5")}
assert all(vp[m]["n"] == "64" for m in methods)
rates = rows("variance_pass/paired.csv", group="new_A", margin="5", metric="V_upper")
assert [r["control"] for r in rates] == list(methods[1:])
assert all(r["final"] == "pending" for r in rates)
keys = dict(outcome="re78", estimator="diff", subset="all")
cr, = rows("observed_placebo/summary.csv", method="random", **keys)
pairs = [r for r in rows("observed_placebo/paired.csv", **keys)
         if r["left"].endswith("_5") and (r["right"] == "random" or r["right"].endswith("_5"))]
assert len(pairs) == 6 and all(r["n"] == "30" and -0.01 <= float(r["rmse_lo"])
                               <= float(r["rmse_hi"]) <= 0.01 for r in pairs)
against_cr = {r["left"]: r for r in pairs if r["right"] == "random"}
obs, = rows("observed_effect/observed.csv")
checks = rows("observed_effect/checks.csv")
assert len(checks) == 90 and all(r["accepted"] == "0" for r in checks)
effect = rows("observed_effect/means.csv")
for m in methods[1:]:
    contrasts = [r for r in effect if r["family"] == m]
    assert len(contrasts) == 13 and all(float(r["low"]) <= 0 <= float(r["high"]) for r in contrasts)
    if m == "joint":
        assert {float(r["delta"]) > 0 for r in contrasts} == {True, False}

for lang in ("ja", "en"):
    path = root / "paper" / lang / "main.md"
    text = path.read_text()
    cap = text.split("### 6.2 ")[1].split("### 6.3 ")[0]
    supp = text.split("### 6.6 ")[1].split("## 7. ")[0]
    for col in ("V_upper", "joint95"):
        sep = ("、", "、") if lang == "ja" else (", ", " and ")
        a, b, c = [vp[m][col] for m in methods]
        assert a + sep[0] + b + sep[1] + c in cap
    for r in rates:
        assert interval(r, ("delta_pp", "lo_pp", "hi_pp")) in cap
    assert f'{1000 * float(cr["rmse"]):.2f}' in supp
    for m in methods:
        assert interval(against_cr[m + "_5"], ("rmse_diff", "rmse_lo", "rmse_hi"), 1000) in supp
    assert f'{1000 * float(obs["diff"]):,.2f}' in supp
    links = re.findall(r"\]\(([^)]+)\)", text)
    assert len(links) == 10
    for link in links:
        assert link.startswith("https://") or (path.parent / link).is_file()
    print(lang, "OK: cap and joint counts, paired intervals, placebo, observed gap, 13 imputations, links")
