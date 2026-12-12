import csv
import json
import unittest

from experiments.spectra_followup.floor import check
from experiments.spectra_followup.joint import BUDGETS, ROOT, SOURCE, records, original
from experiments.spectra_followup.report import generate


class TestFollowup(unittest.TestCase):
    def test_ids(self):
        data = records()
        self.assertEqual(len(data), 32)
        pending = {k for k,r in data.items() if r["results"]["floor"]["status"] == "pending"}
        excluded = {k for k,r in data.items() if r["results"]["joint"]["status"] == "unresolved"}
        self.assertEqual(excluded, {k for k,r in data.items() if not original(r)})
        self.assertEqual(len(excluded), 16)
        self.assertEqual(len(pending), 8)
        self.assertTrue(pending < excluded)
        self.assertEqual(pending, set(json.loads((ROOT/"floor.json").read_text())))

    def test_independent(self):
        data = records()
        for k, result in json.loads((ROOT/"floor.json").read_text()).items():
            case = data[k]["case"]
            self.assertEqual(result["status"], "numerical")
            row = result["trials"][-1]
            for test in (result["boundary"], row["check"]):
                self.assertLess(max(test["order_diff"], test["solver_diff"]), 1e-11)
            self.assertLess(max(row["V"], row["check"]["high"]["V"])+1e-11, case["tau"]-1e-8)
            self.assertLess(max(abs(row["delta_L"]), abs(row["angular_delta"]))+1e-11, 1e-7)
            if k == "four-0.01-high":
                self.assertLess(check(case, row)["solver_diff"], 1e-11)

    def test_search(self):
        data = records()
        for k, stages in map(json.loads, (ROOT/"joint.jsonl").read_text().splitlines()):
            self.assertEqual([s["budget"] for s in stages], list(BUDGETS[:len(stages)]))
            for s in stages:
                self.assertLessEqual(s["splits"], s["budget"])
                self.assertTrue(s["feasible"])
                self.assertLessEqual(s["point"]["V"], data[k]["case"]["tau"]-1e-9)
                self.assertLessEqual(s["loss"][0], s["loss"][1]+1e-12)
                if s["pending"]:
                    self.assertEqual(s["optimality"], "unresolved")
                    self.assertEqual(s["z"][0], min(i["left"] for i in s["pending"]))
            if len(stages) < len(BUDGETS):
                self.assertNotIn("budget", stages[-1]["reason"])

    def test_comparison(self):
        report = generate()
        with (SOURCE/"rows.csv").open() as f:
            old = {(r["id"], r["method"]): float(r["relative"]) for r in csv.DictReader(f)
                   if r["active5"] == "True" and r["relative"]}
        self.assertEqual(len(old), 80)
        for row in report["rows.csv"]:
            key = row["id"], row["method"]
            if key in old:
                self.assertEqual(old[key], row["relative"])
            if row["status"] == "unresolved":
                self.assertNotIn("relative", row)
        for name, rows in report.items():
            with (ROOT/name).open() as f:
                saved = list(csv.DictReader(f))
            self.assertEqual(len(saved), len(rows))
            for a,b in zip(saved, rows):
                self.assertEqual(a, {k: "" if b.get(k) is None else str(b[k]) for k in a})

    def test_four_method_cohorts(self):
        report = generate()
        with (SOURCE/"rows.csv").open() as f:
            old = {r["id"] for r in csv.DictReader(f) if r["active4"] == "True"}
        self.assertEqual(len(old), 24)
        for agg in report["active4.csv"]:
            group = agg["group"]
            self.assertEqual(agg["n"], {"original": 24, "new": 8, "combined": 32}[group])
            pool = [r for r in report["rows.csv"]
                    if r["analysis"] == "primary" and r["method"] == agg["method"]
                    and (group == "combined" or (r["id"] in old) == (group == "original"))]
            self.assertEqual(agg["minimum"], min(r["relative"] for r in pool))
            self.assertEqual(agg["maximum"], max(r["relative"] for r in pool))
            self.assertEqual(agg["extra_s"], sum(r["extra_s"] for r in pool))
