import json
import unittest

from experiments.spectra.run import ROOT, METHODS, design, floor_candidate, run
from experiments.spectra.report import OK, flatten, summarize, pairs


class SpectraTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.records = [json.loads(line) for line in (ROOT/"raw.jsonl").read_text().splitlines()]
        cls.rows = [r for rec in cls.records for r in flatten(rec)]

    def test_inputs(self):
        cases = [r["case"] for r in self.records]
        self.assertEqual(cases,json.loads((ROOT/"inputs.json").read_text()))
        self.assertEqual(len(set(c["id"] for c in cases)),80)
        for c,expected in zip(cases,design(),strict=True):
            self.assertEqual(c["id"],expected["id"])
            self.assertAlmostEqual(c["tau"],expected["tau"])
            self.assertAlmostEqual(sum(x*n for x,n in zip(c["lam"],c["n"])),c["d"])
            self.assertLess(c["m"],c["e"])

    def test_pending_not_adopted(self):
        for status in ("pending","failed"):
            self.assertEqual(floor_candidate(dict(status=status,boundary=1,trials=[2])),1)
        for r in self.rows:
            if r["status"] not in OK or r["ref_status"] not in OK:
                self.assertNotIn("gap",r)
            if r["layer"] in ("ball","infeasible"):
                self.assertNotIn(r["status"],OK)

    def test_live_two(self):
        case = next(c for c in design() if c["name"]=="two" and c["layer"]=="low")
        result = run(case)["results"]
        self.assertLess(max(result["floor"]["control"].values()),2e-11)
        self.assertEqual(result["Euclidean"]["status"],"violates")

    def test_measurements(self):
        for record in self.records:
            c = record["case"]
            for method in METHODS:
                r = record["results"][method]
                if r["status"] not in OK:
                    continue
                pt = r["point"]
                self.assertLessEqual(abs(pt["F"]-c["p"]),1e-12)
                self.assertLess(max(pt["v"]),c["tau"])
                self.assertAlmostEqual(pt["L"],sum(x*n*v for x,n,v in
                    zip(c["lam"],c["n"],pt["v"],strict=True)))
                if r["status"]=="certified":
                    self.assertLessEqual(float(pt["bounds"]["V"][1]),c["tau"])
                    self.assertLessEqual(float(pt["gap_upper"]),1e-7)
                if method=="joint":
                    self.assertFalse(r["pending"])

    def test_populations(self):
        self.assertEqual(len(self.rows),480)
        for s in summarize(self.rows):
            if s["layer"]=="all":
                self.assertEqual(s["n"],80)
        for s in pairs(self.rows):
            self.assertEqual(s["n"],dict(all6=16,active4=24,active5=16)[s["group"]])
        for rec in self.records:
            for err in rec["results"]["floor"].get("control",{}).values():
                self.assertLess(err,2e-11)
