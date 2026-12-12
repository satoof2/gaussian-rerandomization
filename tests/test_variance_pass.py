import csv
import unittest

from experiments.variance_pass import summary as vp


class PassTest(unittest.TestCase):
    def test_flags_and_unavailable(self):
        edge = dict(status="ok", V=.18, V_upper=.18, F=.009,
                    F_interval=[.009, .011], joint=True, joint95=True)
        self.assertTrue(all(vp.flags(edge).values()))
        self.assertFalse(vp.flags(dict(edge, F_interval=[.009, .011001], joint95=False))["joint95"])
        with self.assertRaises(ValueError):
            vp.flags(dict(edge, joint=False))
        rows = [edge, dict(status="no_eligible_candidate"),
                dict(status="insufficient", F=.00001, F_interval=[0, .001]),
                dict(edge, V=.181, V_upper=.19, joint=False, joint95=False)]
        data = [dict(rules={"floor_0": {"A": x}}) for x in rows]
        totals, _, _ = vp.totals("new_A", data, 0, "floor")
        self.assertEqual(totals["n"], 4)
        for k in ("no_candidate", "insufficient", "V_excess", "upper_excess", "V_upper"):
            self.assertEqual(totals[k], 1)

    def test_intervals(self):
        for n, p in ((30, 1), (64, 2)):
            d, lo, hi = vp.difference(0, 0, n, p)
            self.assertEqual(d, 0)
            self.assertAlmostEqual(hi, 1-(.05/(4*p))**(1/n))
            self.assertAlmostEqual(lo, -hi)
            self.assertEqual(vp.decision(lo, hi), "pending" if n == 30 else "equivalent")
            d, lo, hi = vp.difference(n, 0, n, p)
            self.assertLess(lo, hi)
            self.assertEqual((d, hi), (1, 1))
            self.assertEqual(vp.decision(lo, hi), "floor")
            self.assertEqual(vp.decision(-hi, -lo), "control")
        self.assertEqual(vp.decision(.05, .20), "pending")
        k, power = vp.sensitivity()
        self.assertEqual(k, 20)
        self.assertAlmostEqual(power, .9420597, places=6)

    def test_old(self):
        old = vp.read(vp.ROOT, vp.OLD)
        for m, u, j in [(0, [1,8,5], [1,5,4]), (5, [17,22,17], [14,19,15]),
                        (10, [30,30,30], [25,25,26])]:
            rows = [vp.totals("old_A", old, m, f)[0] for f in vp.FAMILIES]
            self.assertEqual([r["V_upper"] for r in rows], u)
            self.assertEqual([r["joint95"] for r in rows], j)
            self.assertEqual([r["lost_F_interval"] for r in rows], [a-b for a,b in zip(u,j)])

    def test_new(self):
        old, new = vp.read(vp.ROOT, vp.OLD), vp.read(vp.HERE, vp.SEEDS)
        self.assertFalse(set(vp.OLD) & set(vp.SEEDS))
        for r in new:
            for i, name in enumerate(("cal", "A", "C", "bootA", "bootC"), 1):
                self.assertEqual(r["streams"][name], [r["seed"], i])
            for name, item in r["rules"].items():
                self.assertLessEqual(item["eligible"], 42)
                if item["calibration"] is not None:
                    m = int(name.split("_")[1])
                    self.assertLessEqual(item["calibration"]["V"], .18*(1-m/100))
                    for key in ("A", "C"):
                        x = item[key]
                        self.assertEqual(x["n"], 200000)
                        self.assertAlmostEqual(x["F"], x["count"]/200000)
        results = vp.tables(old, new)
        for name, rows in zip(("summary", "paired", "boundary"), results):
            with (vp.HERE / (name+".csv")).open() as src:
                saved = list(csv.DictReader(src))
            self.assertEqual(len(saved), len(rows))
            for line, row in zip(saved, rows):
                for k, v in row.items():
                    if isinstance(v, float):
                        self.assertAlmostEqual(float(line[k]), v, places=10)
                    else:
                        self.assertEqual(line[k], "" if v is None else str(v))
        totals, pairs, checks = results
        self.assertEqual((len(totals), len(pairs), len(checks)), (27,108,9))
        self.assertEqual(sum(p["final"] is not None for p in pairs), 2)
        lookup = {(x["group"], x["margin"], x["family"]): x for x in totals}
        for p in pairs:
            self.assertEqual(sum(p[k] for k in ("both","floor_only","control_only","neither")), p["n"])
            a, b = [lookup[p["group"],p["margin"],f][p["metric"]] for f in ("floor",p["control"])]
            self.assertEqual(a, p["both"]+p["floor_only"])
            self.assertEqual(b, p["both"]+p["control_only"])
            self.assertAlmostEqual(p["delta_pp"], 100*(a-b)/p["n"])
        for row in checks:
            key = f'{row["family"]}_{row["margin"]}'
            rules = [r["rules"][key] for r in new]
            flips = sum((x["A"]["V_upper"] <= .18) != (x["C"]["V_upper"] <= .18)
                        for x in rules if x["A"]["status"] == x["C"]["status"] == "ok")
            self.assertEqual(row["all_V_upper_flips"], flips)
