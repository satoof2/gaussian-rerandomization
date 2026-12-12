"""Hold the refitted ellipsoid's calibration directions fixed across all rules."""
import csv
from pathlib import Path

import numpy as np
from scipy.stats import t

from experiments.estimation.run import design, saved
from experiments.finite.check import moments

HERE = Path(__file__).parent


def compare(record, balanced):
    w, m, tr, d, z, rules, masks = design(record, balanced)
    n = len(w)
    h = np.sqrt(1/m + 1/(n-m))
    for label in ("worst_V", "worst_R"):
        b = np.array(rules["refit"][label])
        y0 = w @ b
        np.testing.assert_allclose(y0.var(ddof=1), 1, atol=1e-12, rtol=0)
        # Constant unit effect. Subtract the finite ATE after taking both means.
        err = z @ (y0+1)/m - (~z) @ y0/(n-m) - 1
        np.testing.assert_allclose(err, h*(d @ b), atol=1e-12, rtol=0)
        for name, mask in masks.items():
            mu, k, (loss, v, _, r, _) = moments(d[mask], tr)
            a = err[mask]
            bias, var, mse = a.mean(), a.var(), np.mean(a*a)
            np.testing.assert_allclose([bias, var, mse],
                                       [h*(mu@b), h*h*(b@k@b), h*h*(b@k@b+(mu@b)**2)],
                                       atol=1e-12, rtol=0)
            if var/h**2 > v+1e-12 or mse/h**2 > r+1e-12:
                raise ArithmeticError("Rayleigh bound exceeded")
            f = mask.mean()
            joint = None if name == "random" else bool(.009 <= f <= .011 and v <= .18)
            yield dict(treated=m, seed=record["evaluation_seed"], direction=label,
                       rule=name, accepted=mask.sum(), F=f, L=loss, V=v, R=r,
                       joint=joint, bias=bias, bias2=bias**2, variance=var, mse=mse)


def paired(rows):
    index = {(a["treated"], a["seed"], a["direction"]): a
             for a in rows if a["rule"] == "refit"}
    groups = {}
    for a in rows:
        if a["rule"] == "refit":
            continue
        m, seed, label = a["treated"], a["seed"], a["direction"]
        ref = index[m, seed, label]
        for subset in ("all", "joint"):
            for key in ("variance", "mse"):
                values = groups.setdefault((m, label, a["rule"], subset, key), [])
                if subset == "all" or (a["joint"] is not False and ref["joint"]):
                    values.append(a[key]-ref[key])
    for (m, label, rule, subset, metric), values in groups.items():
        n = len(values)
        mean = np.mean(values) if n else None
        radius = t.ppf(.975, n-1)*np.std(values, ddof=1)/np.sqrt(n) if n>1 else None
        yield dict(treated=m, direction=label, rule=rule, subset=subset, metric=metric,
                   pairs=n, delta=mean, lo=mean-radius if n>1 else None,
                   hi=mean+radius if n>1 else None)


def write(path, rows):
    with path.open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    rows = []
    for balanced in (False, True):
        for record in saved():
            rows.extend(compare(record, balanced))
            print(balanced, record["evaluation_seed"], flush=True)
    write(HERE/"common.csv", rows)
    write(HERE/"common_pairs.csv", list(paired(rows)))
