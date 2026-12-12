"""Run from project root. Validate a temporary copy before importing frozen code."""
import csv
import hashlib
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

for var in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[var] = "1"

if not __debug__:
    raise RuntimeError("Run without -O")
base = Path(__file__).resolve().parent
with TemporaryDirectory() as tmp:
    for line in (base / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ")
        dest = Path(tmp) / name
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_bytes(Path(name).read_bytes())
        assert hashlib.sha256(dest.read_bytes()).hexdigest() == digest, name
    os.chdir(tmp)
    sys.path.insert(0, tmp)
    import numpy
    import scipy
    from experiments.variance_pass.run import experiment
    from experiments.matched_risk.run import records, replay
    print(sys.version.split()[0], numpy.__version__, scipy.__version__)
    with open("experiments/variance_pass/results.jsonl") as f:
        ref = json.loads(next(f))
    assert experiment(904001) == ref
    print("904001 calibration + A/C + bootstrap exact")
    with open("experiments/matched_risk/results.csv") as f:
        expected = [r for r in csv.DictReader(f) if r["seed"] == "903001"]
    for row, ref in zip(replay(records()[0]), expected, strict=True):
        assert {k: "" if v is None else str(v) for k, v in row.items()} == ref
    print("903001 frozen rules + A exact rows", len(expected))
    from experiments.calibration_sensitivity import run
    from unittest.mock import patch
    ref = records()[0]
    d = run.simulate(run.population(), numpy.random.default_rng([903001, 1]))
    with patch.object(run, "select", wraps=run.select) as select:
        rules, _ = run.calibrate(run.Sample(d, numpy.array(ref["transform"])), ref["gaussian"])
    assert len(select.call_args_list) == 9
    for call in select.call_args_list:
        candidates, m = call.args
        assert len(candidates) == 42
        key = candidates[0]["family"] + "_" + str(m)
        assert rules[key]["calibration"] == ref["rules"][key]["calibration"]
    print("903001 calibration 3 x 42, selected rules exact")
    os.chdir(base)
