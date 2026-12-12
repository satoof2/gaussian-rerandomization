"""Replay calibration stream A with frozen rules and common estimation outcomes."""
import hashlib
import json
from pathlib import Path

import numpy as np

from experiments.calibration_sensitivity.run import MARGINS, SEEDS, Sample
from experiments.estimation.common import write
from experiments.estimation.run import draw, evaluate_rule
from experiments.finite.check import moments, population

HERE = Path(__file__).parent
SOURCE = HERE.parent / "calibration_sensitivity/results.jsonl"
FAMILIES = ("floor", "joint", "sum")
H2 = 1/185 + 1/260


def records():
    raw = SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest() not in (HERE / "plan.md").read_text():
        raise ValueError("Unexpected calibration version")
    data = list(map(json.loads, raw.splitlines()))
    if [r["seed"] for r in data] != list(SEEDS):
        raise ValueError("Unexpected seed list")
    return data


def directions(tr, floor):
    mu = np.array(floor["mu"])
    k = np.array(floor["K"])
    result = {}
    for name, mat in (("worst_V", k), ("worst_R", k + np.outer(mu, mu))):
        b = tr @ np.linalg.eigh(tr.T @ mat @ tr)[1][:, -1]
        result[name] = b * np.sign(b[np.argmax(abs(b))])
    return result


def replay(record):
    w = population()
    seed = record["seed"]
    if record["streams"]["A"] != [seed, 2] or record["n"] != 200000:
        raise ValueError(seed)
    d, z = draw(w, 185, [seed, 2], keep=True)
    tr = np.array(record["transform"])
    sample = Sample(d, tr)
    for margin in MARGINS:
        rules = record["rules"]
        common = directions(tr, rules[f"floor_{margin}"]["calibration"])
        for family in FAMILIES:
            item = rules[f"{family}_{margin}"]
            rule, a = item["calibration"], item["A"]
            if a["status"] != "ok" or rule["family"] != family:
                raise ValueError((seed, margin, family))
            score = sample.score(family, rule["coefficient"], record["gaussian"]["lam"])
            mask = score <= rule["t"]
            accepted = d[mask]
            _, _, (loss, v, *_) = moments(accepted, tr)
            if mask.sum() != a["count"] or mask.mean() != a["F"]:
                raise ValueError((seed, margin, family, "count or F"))
            np.testing.assert_allclose([loss, v], [a["L"], a["V"]], rtol=0, atol=1e-12)
            info = dict(seed=seed, margin=margin, family=family, count=len(accepted),
                        F=mask.mean(), L=loss, V=v, point=int(a["joint"]), interval=int(a["joint95"]))
            rows = list(evaluate_rule(w, 185, tr, accepted, z[mask], common))
            for est in ("diff", "fixed", "ols"):
                pcs = [x for x in rows if x["model"].startswith("pc") and x["estimator"] == est]
                avg = {k: np.mean([x[k] for x in pcs]) for k in ("bias2", "variance", "mse")}
                error = abs(avg["mse"] - H2*loss/6) if est == "diff" else None
                if error is not None and error > 1e-12:
                    raise ArithmeticError(error)
                rows.append(dict(model="sphere", estimator=est, truth=1., bias=0.,
                                 **avg, cross=None, identity_error=error))
            for row in rows:
                yield dict(info, **row)


if __name__ == "__main__":
    rows = []
    for record in records():
        rows.extend(replay(record))
        print(record["seed"], len(rows), flush=True)
    write(HERE / "results.csv", rows)
