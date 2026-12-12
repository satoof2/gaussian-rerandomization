"""Recover only the missing left loss at the original 12-split limit."""
import json
from time import perf_counter

from experiments.transport.contour import trace
from .joint import ROOT, original, records


def recover(rec):
    case, row = rec["case"], rec["results"]["joint"]
    z = min(i["left"] for i in row["pending"])
    start = perf_counter()
    left = trace([z], case["lam"], case["n"], case["p"], method="direct").points[0]
    return dict(seconds=perf_counter()-start, z=[z, row["point"]["z"]],
                loss=[left.loss, row["point"]["L"]])


if __name__ == "__main__":
    data = {k: recover(r) for k, r in records().items() if not original(r)}
    (ROOT/"baseline.json").write_text(json.dumps(data, allow_nan=False, indent=2)+"\n")
