"""Post hoc decomposition of placebo results. Never fit or select an acceptance rule."""
from concurrent.futures import ProcessPoolExecutor
import csv
import json
from pathlib import Path

import numpy as np

from experiments.observed_placebo.design import SOURCE, N, controls, draw
from experiments.observed_placebo.run import Sample, acceptance, load_design, OUTCOMES
from experiments.observed_placebo.summary import describe, read

HERE = Path(__file__).parent
METHODS = ("random", "floor_5", "joint_5", "sum_5")
TERMS = ("p2", "u2", "cross", "mse")


def project(w, tr, y):
    z = (w-w.mean(0)) @ tr
    centered = y-y.mean()
    b = np.linalg.lstsq(z, centered, rcond=None)[0]
    fitted = z @ b
    residual = centered-fitted
    cov = np.cov([fitted, residual]) * (4/len(w))
    mse = centered.var(ddof=1)*4/len(w)
    pc = 4*b**2/len(w)
    np.testing.assert_allclose([pc.sum(), cov.sum(), cov[0, 1]],
                               [cov[0, 0], mse, 0], atol=1e-13, rtol=0)
    exact = dict(p2=cov[0, 0], u2=cov[1, 1], cross=2*cov[0, 1], mse=mse,
                 r2=cov[0, 0]/mse, pc_p2=pc.tolist(), pc_r2=(pc/mse).tolist(),
                 beta=(tr @ b).tolist())
    return b, residual, exact


def terms(parts, u, raw):
    p = parts.sum(axis=1)
    p2 = np.mean(p*p)
    u2 = np.mean(u*u)
    cross = 2*np.mean(p*u)
    mse = np.mean(raw*raw)
    diagonal = np.mean(parts**2, axis=0)
    return dict(p2=p2, u2=u2, cross=cross, mse=mse,
                error=abs(p2+u2+cross-mse), pc_offdiag=p2-diagonal.sum(),
                **{f"pc{i}": v for i, v in enumerate(diagonal, 1)})


def evaluate(rep, w, tr, lam, outcomes, b, stream, size=N):
    seed = rep["seed"]
    key = rep["evaluation_seed"] if stream == "original" else [seed, 106]
    d, raw = draw(w, key, size, outcomes)
    parts = (d @ tr)*b*(2/np.sqrt(len(w)))
    u = raw[:, 2]
    err = np.max(np.abs(parts.sum(axis=1)+u-raw[:, 0]))
    if err > 1e-11:
        raise ArithmeticError("income contrast mismatch")
    sample = Sample(d, tr)
    complement = Sample(-d, tr)
    rows = []
    for method in METHODS:
        mask = np.ones(size, bool)
        if method != "random":
            rule = rep["selected"][method]["rule"]
            mask = acceptance(sample, lam, rule)
            np.testing.assert_array_equal(mask, acceptance(complement, lam, rule))
        rows.append(dict(stream=stream, seed=seed, method=method, count=int(mask.sum()),
                         contrast_error=err, **terms(parts[mask], u[mask], raw[mask, 0])))
    return rows


def check(rows, saved):
    errors = []
    for r in rows:
        if r["stream"] == "original":
            old = saved[r["seed"], r["method"], "re78", "diff"]
            if old["status"] != "ok" or int(old["count"]) != r["count"]:
                raise ValueError("acceptance mismatch")
            errors.append(abs(float(old["mse"])-r["mse"]))
    if len(errors) != 120 or max(errors) > 1e-13 or max(r["error"] for r in rows) > 1e-13:
        raise ArithmeticError("incomplete replay or MSE mismatch")
    return max(errors)


def aggregate(rows):
    for stream in ("original", "independent"):
        data = {(r["seed"], r["method"]): r for r in rows if r["stream"] == stream}
        seeds = sorted(s for s, m in data if m == "random")
        for method in METHODS:
            for term in (*TERMS, *(f"pc{i}" for i in range(1, 7)), "pc_offdiag"):
                values = np.array([data[s, method][term] for s in seeds])
                baseline = np.array([data[s, "random"][term] for s in seeds])
                diff, lo, hi = describe(values-baseline)
                yield dict(stream=stream, method=method, term=term, n=len(values),
                           mean=values.mean(), diff=diff, lo=lo, hi=hi)


def write(name, rows):
    with (HERE / name).open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def main():
    saved = read()
    reps, w, tr, lam = load_design()
    y = controls(SOURCE, OUTCOMES)
    b, residual, exact = project(w, tr, y[:, 0])
    outcomes = np.column_stack((y, residual))
    with ProcessPoolExecutor(max_workers=3) as pool:
        jobs = [pool.submit(evaluate, rep, w, tr, lam, outcomes, b, stream)
                for stream in ("original", "independent") for rep in reps]
        rows = [r for job in jobs for r in job.result()]
    exact.update(eigenvalues=lam.tolist(), replay_max_error=check(rows, saved),
                 decomposition_max_error=max(r["error"] for r in rows),
                 contrast_max_error=max(r["contrast_error"] for r in rows))
    write("results.csv", rows)
    write("summary.csv", list(aggregate(rows)))
    (HERE / "population.json").write_text(json.dumps(exact, indent=2, allow_nan=False)+"\n")


if __name__ == "__main__":
    main()
