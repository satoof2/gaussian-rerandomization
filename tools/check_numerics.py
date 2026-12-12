"""Recompute the five tables of Section 5 from saved results without writing files."""
import csv
import json
import re
from collections import Counter
from decimal import Decimal as D, ROUND_CEILING, ROUND_FLOOR, getcontext
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parents[1]
EXP = ROOT / "experiments"
METHODS = ("floor", "Mahalanobis", "ridge", "sum", "joint", "Euclidean")


def rows(name):
    with (EXP / name).open(newline="") as stream:
        return list(csv.DictReader(stream))


def rounded_pair(lo, hi, places):
    assert lo <= hi and f"{lo:.{places}f}" == f"{hi:.{places}f}", (lo, hi)
    return f"{lo:.{places}f}"


def reference_tables():
    ref, = [r for r in rows("floor_check/results.csv")
            if (r["case"], r["digits"], r["kind"]) == ("base", "50", "interior")]
    err = 100 * D(ref["tol"])
    base = D(ref["L"])
    lower, upper = D(ref["B"]) - err, base + err
    assert 0 < upper - lower < D("1.70e-21")
    fixed = {r["method"]: r for r in rows("comparison/feasible.csv")}
    assert D(fixed["floor"]["L"]) == base
    candidates = []
    for method in ("floor", "joint", "sum", "ridge", "Mahalanobis"):
        row = fixed[method]
        lo, hi = D(row["L_lo"]), D(row["L_hi"])
        assert lo <= D(row["L"]) <= hi and row["status"] == "feasible"
        # The reference row is compared with itself, so its excess is exactly zero.
        pct = "0.00" if method == "floor" else rounded_pair(
            100 * (lo / (base + err) - 1), 100 * (hi / (base - err) - 1), 2)
        assert pct == f"{100 * D(row['relative_vs_inner']):.2f}"
        candidates.append([rounded_pair(lo, hi, 9), pct])

    cert = {s.split()[1]: list(map(D, s.split()[2:]))
            for s in (EXP / "solver/results.txt").read_text().splitlines()
            if s.startswith("certified ")}
    assert cert["z"][1] == D(fixed["joint"]["parameter"])
    families = json.loads((EXP / "family_optima/bounds.json").read_text())["base"]
    minima = []
    for method in ("joint", "sum", "ridge"):
        if method == "joint":
            lo, hi = cert["L"]
            interval = f"({lo}, {hi})"
        else:
            result = families[method]
            assert result["status"] == "certified"
            lo, hi = map(D, result["L"])
            left = lo.quantize(D("1e-14"), rounding=ROUND_FLOOR)
            right = hi.quantize(D("1e-14"), rounding=ROUND_CEILING)
            interval = f"[{left}, {right}]"
        minima.append([interval, rounded_pair(100 * (lo / upper - 1), 100 * (hi / lower - 1), 2)])
    return candidates, minima


def spectra_tables():
    raw = rows("spectra/rows.csv")
    follow = rows("spectra_followup/rows.csv")
    interior = [r for r in raw if r["layer"] in ("low", "high")]
    primary, sensitivity = ([r for r in follow if r["analysis"] == a]
                            for a in ("primary", "candidate"))

    def passes(data, method):
        return {r["id"] for r in data if r["method"] == method
                and r["status"] in ("certified", "numerical")}

    def common(data, n):
        return set.intersection(*(passes(data, method) for method in METHODS[:n]))

    ids = {r["id"] for r in interior}
    assert len(ids) == 32 and len({r["id"] for r in raw}) == 80
    for data, size in ((raw, 80), (primary, 32), (sensitivity, 32)):
        assert len(data) == len({(r["id"], r["method"]) for r in data}) == size * len(METHODS)
        for row in data:
            if row["status"] in ("certified", "numerical"):
                assert abs(D(row["F_minus_p"])) <= D("1e-12") and D(row["V_minus_tau"]) < -D("1e-12")
    assert common(raw, 6) == {r["id"] for r in raw if r["layer"] == "inactive"}
    assert len(common(interior, 4)) == 24
    four, five, all_candidates = common(primary, 4), common(primary, 5), common(sensitivity, 5)
    assert four == all_candidates == ids and five == common(interior, 5) and len(five) == 16
    assert Counter(r["status"] for r in primary if r["method"] == "floor") == {
        "certified": 12, "numerical": 20}
    counts = [[str(len(passes(data, m))) for data in (raw, interior, primary)] for m in METHODS]
    medians = []
    for method in METHODS[:5]:
        values = []
        columns = [(primary, four), (primary, five), (sensitivity, ids - five), (sensitivity, ids)]
        for column, (data, pool) in enumerate(columns):
            if method == "joint" and column == 0:
                values.append("—")
                continue
            subset = [r for r in data if r["method"] == method and r["id"] in pool]
            assert len(subset) == len(pool)
            pct = median(100 * (D(r["L"]) / D(r["reference"]) - 1) for r in subset)
            values.append(f"{pct:.7f}" if method == "floor" else f"{pct:.3f}")
        medians.append(values)
        if method in ("ridge", "sum"):
            small = [r["name"] for r in primary if r["method"] == method
                     and D(r["L"]) - D(r["ref_high"]) <= D("1e-9") * max(1, D(r["L"]))]
            assert Counter(small) == {"two": 4, "near": 4}
    return counts, medians


def contour_table():
    log = (EXP / "transport/results.txt").read_text()
    dense = log.split("ascending n=1030\n")[1].split("\n\n")[0]
    result = []
    for method in ("direct", "warm", "reuse", "interpolate", "hgm"):
        record = dense.split(method + " total ms sorted ")[1].split("failed=0/1030")[0]
        runtime = median(map(D, record.splitlines()[0].split()))
        solves = re.search(r"roots=(\d+)", record)[1]
        total = D(re.search(r"total\+audit ms=([\d.]+)", record)[1])
        result.append([solves, f"{runtime:.2f}", f"{total:.2f}"])
    assert dense.count("failed=0/1030") == len(result)
    return result


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks")
    getcontext().prec = 80
    expected = [*reference_tables(), *spectra_tables(), contour_table()]
    sections = []
    for lang in ("ja", "en"):
        text = (ROOT / "paper" / lang / "main.md").read_text()
        sections.append(text.split("\n## 5. ", 1)[1].split("\n## 6. ", 1)[0])
    for section in sections:
        tables = re.findall(r"(?:^\|.*\n)+", section, re.M)
        assert len(tables) == len(expected)
        for i, (table, target) in enumerate(zip(tables, expected), 1):
            actual = [[cell.strip() for cell in row.split("|")[2:-1]]
                      for row in table.splitlines()[2:]]
            assert actual == target, (i, actual, target)
    for pattern in (r"\$\$.*?\$\$", r"(?<!\$)\$[^\n$]+\$(?!\$)", r"\d+\.\d+"):
        a, b = [re.findall(pattern, section, re.S) for section in sections]
        assert Counter(a) == Counter(b), (Counter(a) - Counter(b), Counter(b) - Counter(a))
    print("OK: 5 tables per language, paired input sets, math and decimal values")


if __name__ == "__main__":
    main()
