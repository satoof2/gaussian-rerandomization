"""Run from repository root, with single-thread BLAS."""
import csv
import json
from pathlib import Path

import numpy as np

from experiments.finite.check import N, TARGET, cutoff, differences, moments, population
from experiments.finite_floor.run import calibrate, scores, whitening
from experiments.floor_solver.solve import solve

HERE = Path(__file__).parent
SOURCE = HERE.parent / "finite_floor/results.jsonl"
X0, Y0 = 1.134419243394843, .8004887008161871  # finite-population fixed aspect ratio


def draw(w, m, seed, keep=False, size=N):
    rng = np.random.default_rng(seed)
    d = np.empty((size, w.shape[1]))
    z = np.zeros((size, len(w)), dtype=bool) if keep else None
    for j in range(0, size, 1000):
        rows = min(1000, size - j)
        ix = np.argpartition(rng.random((rows, len(w))), m-1, axis=1)[:, :m]
        d[j:j+rows] = differences(w, ix)
        if keep:
            z[j+np.arange(rows)[:, None], ix] = True
    return d, z


def saved():
    with SOURCE.open() as src:
        return [r for r in map(json.loads, src) if r["name"] == "jtrain2"]


def risk(e):
    return np.array([e.mean(), e.var(), e @ e / len(e)])


def theory(d, h, beta, residual):
    """Check the risk identity including the noncentered linear/residual cross product."""
    mu = d.mean(axis=0)
    k = np.cov(d, rowvar=False, bias=True)
    eta = residual.mean()
    cross = 2*h*(beta @ (d.T @ residual)) / len(d)
    bias = h*(mu @ beta) + eta
    var = h*h*(beta @ k @ beta) + residual.var() + cross - 2*h*(mu @ beta)*eta
    mse = h*h*(beta @ (k + np.outer(mu, mu)) @ beta) + np.mean(residual**2) + cross
    return np.array([bias, var, mse]), cross


def check_first():
    r = saved()[0]
    w, m = population(), r["treated"]
    h = np.sqrt(1/m + 1/(len(w)-m))
    d, z = draw(w, m, r["evaluation_seed"], True)
    tr = np.array(r["transform"])
    b = tr[:, 0]
    for name, count in zip(("gaussian", "threshold", "refit"), (1899, 2076, 2063)):
        rule = r["rules"][name]["calibration"]
        a = scores(d, tr, rule["weights"]) <= rule["t"]
        assert a.sum() == count
        for b1, gamma in [(b, 0*b), (b, b/2), (tr[:, -1], b/2)]:
            y0, y1 = w @ b, 1 + w @ b1
            e = z[a] @ y1 / m - (~z[a]) @ y0 / (len(w)-m) - (y1-y0).mean()
            e -= h * (d[a] @ gamma)
            eff = ((len(w)-m)*b1 + m*b)/len(w) - gamma
            expected, _ = theory(d[a], h, eff, np.zeros(count))
            np.testing.assert_allclose(risk(e), expected, atol=1e-12, rtol=0)
        print(name, count, "risk identity checks passed")


def design(r, balanced):
    w = population()
    seed = r["evaluation_seed"]
    if balanced:
        w = w[:-1]
        w = (w - w.mean(0)) / w.std(0, ddof=1)
        m, cs, es = 222, [seed, 11], [seed, 12]
        lam, tr = whitening(w)
        sol = solve(lam, [1]*len(lam), .01, .18)
    else:
        m, cs, es = r["treated"], r["calibration_seed"], seed
        tr, sol = np.array(r["transform"]), r["gaussian"]
    cal, _ = draw(w, m, cs)
    floors = calibrate(cal, tr, sol)
    if not balanced:
        for name, rule in floors.items():
            old = r["rules"][name]["calibration"]
            np.testing.assert_allclose([rule["c"], rule["t"]], [old["c"], old["t"]],
                                       rtol=0, atol=1e-12)
            floors[name] = old
    rules = {name: dict(weights=a["weights"], t=a["t"]) for name, a in floors.items()}
    x = np.sum((cal @ tr)**2, axis=1)
    y = np.sum(cal**2, axis=1)
    for name, val in (("joint", np.maximum(x/X0, y/Y0)), ("mahalanobis", x),
                      ("euclidean", y)):
        rules[name] = dict(t=float(cutoff(val, TARGET)[0]))
    rules["random"] = {}

    def masks(d):
        x = np.sum((d @ tr)**2, axis=1)
        y = np.sum(d**2, axis=1)
        vals = dict(joint=np.maximum(x/X0, y/Y0), mahalanobis=x, euclidean=y)
        for name, rule in rules.items():
            if name == "random":
                yield name, np.ones(len(d), bool)
            else:
                val = scores(d, tr, rule["weights"]) if "weights" in rule else vals[name]
                yield name, val <= rule["t"]

    for name, a in masks(cal):
        mu, k, _ = moments(cal[a], tr)
        for label, mat in (("worst_V", k), ("worst_R", k + np.outer(mu, mu))):
            b = tr @ np.linalg.eigh(tr.T @ mat @ tr)[1][:, -1]
            rules[name][label] = (b * np.sign(b[np.argmax(abs(b))])).tolist()
    d, z = draw(w, m, es, True)
    return w, m, tr, d, z, rules, dict(masks(d))


def standard(x):
    return (x - x.mean()) / x.std(ddof=1)


def models(w, tr, rule):
    axes = tr / np.linalg.norm(tr, axis=0)
    zero = np.zeros(len(w))
    for j, b in enumerate(axes.T):
        yield f"pc{j+1}", b, b, zero
    for label in ("worst_V", "worst_R"):
        b = np.array(rule[label])
        yield label, b, b, zero
    b = axes[:, -1]
    noise = standard(np.random.default_rng(10102026).normal(size=len(w)))
    yield "weak", .1*b, .1*b, noise
    yield "nonlinear", .4*b, .4*b, standard(w[:, 0]**2 + w[:, 4]*w[:, 5])
    yield "heterogeneous", axes[:, 0], b, zero


def evaluate_rule(w, m, tr, d, z, rule):
    n = len(w)
    h = np.sqrt(1/m + 1/(n-m))
    delta = 1/h**2
    # Residualize treatment on intercept and centered W for pooled OLS.
    projection = (d/h) @ np.linalg.inv(w.T @ w)
    denom = delta - np.sum(projection * (d/h), axis=1)
    if np.any(denom < 1e-10):
        raise ArithmeticError("rank-deficient treatment column")
    specs = list(models(w, tr, rule))
    ys = np.column_stack([w @ b0 + u for _, b0, _, u in specs])
    effects = np.column_stack([1 + w @ (b1-b0) for _, b0, b1, _ in specs])
    theta = effects.mean(0)
    dev = effects - theta
    np.testing.assert_allclose(theta, 1, rtol=0, atol=1e-12)
    sums = z @ np.column_stack([ys, dev[:, -1, None]*w])
    totals = sums[:, :len(specs)]
    raw = totals/m - (ys.sum(0)-totals)/(n-m)
    # Only the final specification has heterogeneous effects.
    raw[:, -1] += z @ dev[:, -1] / m
    resids = np.column_stack([u for _, _, _, u in specs])
    residual = (z @ resids) * h**2 - resids.sum(0)/(n-m)
    ols_num = delta*raw - projection @ (w.T @ ys)
    ols_num[:, -1] -= np.sum(projection*sums[:, len(specs):], axis=1)
    ols = ols_num / denom[:, None]
    for j, (label, b0, b1, _) in enumerate(specs):
        eff = ((n-m)*b1 + m*b0)/n
        for est, e, gamma in (("diff", raw[:, j], 0*b0),
                              ("fixed", raw[:, j]-h*(d @ (.5*b0)), .5*b0),
                              ("ols", ols[:, j], None)):
            values = risk(e)
            cross = error = None
            if gamma is not None:
                pred, cross = theory(d, h, eff-gamma, residual[:, j])
                error = float(np.max(abs(values-pred)))
                if error > 1e-11:
                    raise ArithmeticError((label, est, error))
            yield dict(model=label, estimator=est, truth=theta[j], bias=values[0],
                       bias2=values[0]**2, variance=values[1], mse=values[2],
                       cross=cross, identity_error=error)
    # Independent check against a direct refit to the observed outcomes.
    for i in range(2):
        fit = np.linalg.lstsq(np.column_stack([np.ones(n), z[i], w]),
                             ys + z[i, :, None]*effects, rcond=None)[0][1]
        np.testing.assert_allclose(fit-theta, ols[i], rtol=0, atol=1e-11)


def replicate(r, balanced):
    w, m, tr, d, z, rules, masks = design(r, balanced)
    result = []
    for name, mask in masks.items():
        accepted = d[mask]
        _, _, (L, V, mu2, R, _) = moments(accepted, tr)
        count = len(accepted)
        if not balanced and name in r["rules"]:
            old = r["rules"][name]["evaluation"]
            assert count == old["count"]
            np.testing.assert_allclose([L, V], [old["L"], old["V"]], rtol=0, atol=1e-12)
        f = count/len(d)
        joint = None if name == "random" else bool(.009 <= f <= .011 and V <= .18)
        info = dict(treated=m, control=len(w)-m, seed=r["evaluation_seed"], rule=name,
                    accepted=count, F=f, F_minus_p=f-.01, L=L, V=V, V_minus_tau=V-.18,
                    R=R, mu2=mu2, joint=joint)
        rows = list(evaluate_rule(w, m, tr, accepted, z[mask], rules[name]))
        for est in ("diff", "fixed", "ols"):
            pcs = [x for x in rows if x["model"].startswith("pc") and x["estimator"] == est]
            avg = {k: np.mean([x[k] for x in pcs]) for k in ("bias2", "variance", "mse")}
            rows.append(dict(model="sphere", estimator=est, truth=1., bias=0., **avg,
                             cross=None, identity_error=None))
            if est == "diff":
                np.testing.assert_allclose(avg["mse"], (1/m+1/(len(w)-m))*L/w.shape[1],
                                           atol=1e-12, rtol=0)
        result.extend(dict(info, **row) for row in rows)
    return result, rules


def write(name, rows):
    with (HERE / name).open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def run():
    check_first()
    rows, settings = [], []
    for balanced in (False, True):
        for r in saved():
            data, rules = replicate(r, balanced)
            rows.extend(data)
            seed = r["evaluation_seed"]
            settings.append(dict(treated=data[0]["treated"], seed=seed, rules=rules,
                                 calibration_seed=[seed, 11 if balanced else 1],
                                 evaluation_seed=[seed, 12] if balanced else seed))
            print("verified", data[0]["treated"], seed, flush=True)
    write("results.csv", rows)
    (HERE / "settings.json").write_text(json.dumps(settings, indent=2, allow_nan=False)+"\n")


if __name__ == "__main__":
    run()
