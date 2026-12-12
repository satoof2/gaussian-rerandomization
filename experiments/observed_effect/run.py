"""Observed NSW contrast and separate, assumption-dependent design risks."""
from pathlib import Path

import numpy as np
from scipy.stats import t, ttest_ind

from experiments.calibration_sensitivity.run import Sample
from experiments.estimation.common import write
from experiments.estimation.run import draw
from experiments.finite.check import differences, population
from experiments.matched_risk.run import FAMILIES, records

HERE = Path(__file__).parent


def inputs():
    w = population()  # validates the exact CSV and row order
    a = np.genfromtxt("data/raw/jtrain2.csv", delimiter=",", names=True)
    if not all(np.isfinite(a[k]).all() for k in a.dtype.names):
        raise ValueError("Missing data")
    if len(a) != 445 or not np.isin(a["train"], [0, 1]).all() or a["train"].sum() != 185:
        raise ValueError("Unexpected assignment")
    return w, a, a["train"].astype(bool)


def observed(y, z):
    u, v = y[z], y[~z]
    test = ttest_ind(u, v, equal_var=False)
    ci = test.confidence_interval()
    return dict(nt=len(u), nc=len(v), zero_t=sum(u == 0), zero_c=sum(v == 0),
                mean_t=u.mean(), mean_c=v.mean(), diff=u.mean()-v.mean(),
                se=np.sqrt(u.var(ddof=1)/len(u)+v.var(ddof=1)/len(v)),
                df=test.df, low=ci.low, high=ci.high)


def complete(y, z, effect, clip):
    other = y + np.where(z, -effect, effect)
    if clip:
        other = np.maximum(0, other)
    return np.where(z, y, other), np.where(z, other, y)


def scenarios(a, z):
    y = a["re78"]
    for k in (-2, 0, 1, 2, 4):
        yield f"constant{k}", complete(y, z, k, False)
    for key in ("re75", "nodegree"):
        for k in (-4, 4):
            effect = np.where(a[key] > 0, k, -k)
            for clip in (False, True):
                yield f"{key}_{k}" + ("_clip" if clip else ""), complete(y, z, effect, clip)


def errors(z, m, y1, y0):
    """Columns index schedules. Each row has m treated units."""
    n = len(z[0])
    b = y1/m + y0/(n-m)
    return z @ (b - b.mean(axis=0))


def masks(r, d):
    sample = Sample(d, np.array(r["transform"]))
    for f in FAMILIES:
        item = r["rules"][f"{f}_5"]
        rule = item["calibration"]
        score = sample.score(f, rule["coefficient"], r["gaussian"]["lam"])
        yield f, score <= rule["t"], item["A"]


def run():
    w, a, z = inputs()
    write(HERE/"observed.csv", [observed(a["re78"], z)])
    original = differences(w, np.flatnonzero(z)[None, :])
    names, pairs = zip(*scenarios(a, z))
    y1, y0 = np.array(pairs).transpose(1, 2, 0)
    rows, checks = [], []
    for r in records():
        seed = r["seed"]
        d, assignments = draw(w, 185, [seed, 2], keep=True, size=r["n"])
        e = errors(assignments, 185, y1, y0)
        groups = dict(cr=e)
        for f, mask, ref in masks(r, np.vstack((original, d))):
            if mask[1:].sum() != ref["count"] or not ref["count"]:
                raise ValueError((seed, f))
            groups[f] = e[mask[1:]]
            checks.append(dict(seed=seed, family=f, accepted=int(mask[0]),
                               count=ref["count"], F=ref["F"], V=ref["V"],
                               passed=int(ref["joint"])))
        for f, values in groups.items():
            for i, name in enumerate(names):
                err = values[:, i]
                rows.append(dict(seed=seed, family=f, model=name, ate=(y1-y0)[:, i].mean(),
                                 bias=err.mean(), variance=err.var(), mse=np.mean(err**2)))
    write(HERE/"checks.csv", checks)
    write(HERE/"results.csv", rows)
    summary = []
    for name in names:
        def series(f):
            return np.array([x["mse"] for x in rows if x["model"] == name and x["family"] == f])
        base = series("floor")
        for family in ("cr", *FAMILIES):
            v = series(family)
            diff = v-base
            half = t.ppf(.975, len(v)-1)*diff.std(ddof=1)/np.sqrt(len(v))
            summary.append(dict(model=name, family=family, mse=v.mean(), delta=diff.mean(),
                                low=diff.mean()-half, high=diff.mean()+half))
    write(HERE/"means.csv", summary)


if __name__ == "__main__":
    run()
