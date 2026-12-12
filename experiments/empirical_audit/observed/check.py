"""Run from the repository root. Print aggregates only. Never write to the source tree."""
import csv
import hashlib
import json
import os
import sys
import tempfile
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
from statistics import mean, stdev

import numpy as np
from scipy.stats import t

ROOT = Path(__file__).resolve().parents[3]
MANIFEST = ROOT / 'experiments/empirical_audit/SHA256SUMS'
VERSION = 'ec3b6471bb764129584be5706cbffd2336a9a72b026d7aa87c02278a7c457368'
RAW = Path('data/raw/jtrain2.csv')
D = Path('experiments/observed_placebo')
E = Path('experiments/observed_effect')
COLS = 'age educ married nodegree re74 re75'.split()
FAMILIES = ['floor', 'joint', 'sum']


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def snapshot(dest):
    assert digest(MANIFEST) == VERSION
    items = MANIFEST.read_text().splitlines()
    assert len(items) == 48
    for line in items:
        sha, name = line.split()
        src, out = ROOT / name, dest / name
        assert digest(src) == sha
        out.parent.mkdir(exist_ok=True, parents=True)
        out.write_bytes(src.read_bytes())
        assert digest(out) == sha
    print('D1', VERSION, f'{len(items)} files verified in both locations')


def table(path, fields):
    with path.open() as stream:
        rows = list(csv.DictReader(stream))
    index = {tuple(r[k] for k in fields.split()): r for r in rows}
    assert len(rows) == len(index)
    return index


def close(value, ref):
    np.testing.assert_allclose(value, np.asarray(ref, float), atol=1e-10, rtol=1e-10,
                               equal_nan=False)


def interval(values):
    center = mean(values)
    h = stdev(values) * t.isf(.025, len(values)-1) / len(values)**.5
    return np.array([center, center-h, center+h])


def standardize(data):
    x = np.stack([data[k] for k in COLS], axis=1)
    return (x-x.mean(0)) / x.std(0, ddof=1)


def score(d, record, family, rule):
    u = (d @ record['transform'])**2
    x, y = u.sum(-1), (d*d).sum(-1)
    k = rule['coefficient']
    if family == 'floor':
        return u @ np.maximum(record['gaussian']['lam'], k)
    if family == 'joint':
        return np.maximum(x, y/k)
    return y + k*(x-y)


def assignments(seed, n, m):
    # Select the smallest keys by sorting instead of partitioning.
    rng = np.random.default_rng([seed, 2])
    z = np.zeros((200000, n), bool)
    for start in range(0, len(z), 500):
        ix = np.argsort(rng.random((500, n)), axis=1)[:, :m]
        z[start+np.arange(500)[:, None], ix] = True
    assert (z.sum(1) == m).all()
    return z


def placebo(data):
    from experiments.observed_placebo import design, run
    a = data[data['train'] == 0]
    y = np.stack([a['re78'], a['unem78']], axis=1)
    assert len(a) == 260 and (y[:, 0] == 0).sum() == y[:, 1].sum() == 92
    assert np.isin(y[:, 1], [0, 1]).all()
    meta = json.loads((D/'evaluation.json').read_text())
    for name in ['rules', 'results']:
        assert meta[name+'_sha256'] == digest(D/('rules.json' if name == 'rules' else 'results.csv'))
    exact = y.var(0, ddof=1)*2/130
    close(exact, [meta['random_exact_mse'][k] for k in ['re78', 'unem78']])
    print('D4 controls 260 zeros 92 unemployed 92 exact CR income MSE %.9f' % exact[0])
    rules = json.loads((D/'rules.json').read_text())
    assert rules['columns'] == COLS
    reps, w, tr, lam = run.load_design()
    close(standardize(a), w)
    methods = ['random'] + [f'{f}_{m}' for m in (0, 5, 10) for f in FAMILIES]
    seeds = list(map(str, range(104001, 104031)))
    outcomes = ['re78', 'unem78']
    estimators = ['diff', 'ols']
    rows = table(D/'results.csv', 'seed method outcome estimator')
    assert rows.keys() == set(product(seeds, methods, outcomes, estimators))
    metrics = ['bias', 'variance', 'mse', 'rmse']
    for r in rows.values():
        assert r['status'] == 'ok' and int(r['count']) > 6
        f = int(r['count'])/200000
        assert f == float(r['F'])
        if r['method'] == 'random':
            assert f == 1 and r['passed'] == ''
        else:
            assert .009 <= f <= .011
            assert str(float(r['V']) <= .18) == r['passed']
        close(float(r['bias'])**2 + float(r['variance']), r['mse'])
        close(float(r['mse'])**.5, r['rmse'])
        r['rmse'] = float(r['mse'])**.5
    sums = table(D/'summary.csv', 'method outcome estimator subset')
    pairs = table(D/'paired.csv', 'left right outcome estimator subset')
    assert len(sums) == 80 and len(pairs) == 144
    for o, e, sub in product(outcomes, estimators, ['all', 'pass']):
        main = o == 're78' and e == 'diff'
        groups = {}
        for method in methods:
            all_rows = {s: rows[s, method, o, e] for s in seeds}
            passed = {s: r for s, r in all_rows.items() if r['passed'] != 'False'}
            g = groups[method] = all_rows if sub == 'all' else passed
            ref = sums[method, o, e, sub]
            assert (ref['total'], ref['n'], ref['no_candidate'], ref['insufficient']) == (
                '30', str(len(g)), '0', '0')
            if method != 'random':
                close(len(passed), ref['passed'])
                close((30-len(passed))/30, ref['failure_rate'])
            for k in ['F', 'V', 'L', *metrics]:
                close(mean(float(r[k]) for r in g.values()), ref[k])
            if main and (method == 'random' or method.endswith('_5')):
                print('D4', sub, method, len(g), 'USD %.4f' % (1000*float(ref['rmse'])))
        for m in [0, 5, 10]:
            for right, left in combinations(['random'] + [f'{f}_{m}' for f in FAMILIES], 2):
                ref = pairs[left, right, o, e, sub]
                keep = sorted(groups[left].keys() & groups[right].keys())
                assert len(keep) == int(ref['n'])
                for k in metrics:
                    ci = interval([float(groups[left][s][k])-float(groups[right][s][k])
                                   for s in keep])
                    close(ci, [ref[k+'_'+suffix] for suffix in ['diff', 'lo', 'hi']])
                if main and m == 5:
                    assert max(abs(ci)) < .010
                    print('D4', sub, left, '-', right, len(keep), 'USD %.4f [%.4f, %.4f]' % tuple(1000*ci))
    print('D4 results 1200 summary 80 paired 144 OK')
    seed = 104001
    transform, solution = design.model(w)
    fitted = design.fit(w, transform, solution, seed)
    for key, item in fitted['selected'].items():
        ref = reps[0]['selected'][key]
        assert item['eligible'] == ref['eligible'] and item['rule']['family'] == ref['rule']['family']
        for k in ['t', 'count', 'V', 'L', 'coefficient']:
            close(item['rule'][k], ref['rule'][k])
    for r in run.evaluate(fitted, w, transform, solution['lam'], y):
        ref = rows[str(seed), r['method'], r['outcome'], r['estimator']]
        for k in ['count', 'F', 'V', 'L', *metrics]:
            close(r[k], ref[k])
    z = assignments(seed, 260, 130)
    d = (z @ w - (~z) @ w)/np.sqrt(260)
    diff = (z @ y - (~z) @ y)/130
    for method in methods:
        mask = np.ones(len(z), bool)
        if method != 'random':
            rule = reps[0]['selected'][method]['rule']
            mask = score(d, rules, method.split('_')[0], rule) <= rule['t']
        for j, o in enumerate(outcomes):
            ref = rows[str(seed), method, o, 'diff']
            assert mask.sum() == int(ref['count'])
            err = diff[mask, j]
            close([err.mean(), err.var(), np.mean(err**2)], [ref[k] for k in metrics[:3]])
    print('D4 seed 104001 refit 9 evaluation 40 direct mean differences 20 OK')


def enumerate_six():
    # Same schedules and acceptance rule as tests/test_observed_effect.py.
    y1, y0 = [4, 1, 0, 7, 3, 8], [3, 2, 1, 0, 5, 4]
    ids = range(6)
    ate = Q(sum(y1)-sum(y0), 6)
    for m in (2, 3):
        c = 6-m
        universe = list(combinations(ids, m))
        keep = [z for z in universe if (0 in z) == (1 in z)]

        def contrast(fn):
            return mean(fn(z) for z in keep) - mean(fn(z) for z in universe)

        def error(z):
            return Q(sum(y1[i] for i in z), m) - Q(sum(y0[i] for i in ids if i not in z), c) - ate

        b = [Q(a, m)+Q(d, c) for a, d in zip(y1, y0)]
        for z in universe:
            assert error(z) == sum(((i in z)-Q(m, 6))*b[i] for i in ids)
        gap = contrast(lambda z: error(z)**2)
        q = {}
        for i, j in product(ids, repeat=2):
            q[i, j] = contrast(lambda z: ((i in z)-Q(m, 6))*((j in z)-Q(m, 6)))
            if i == j:
                assert q[i, i] == (1-Q(m, 3))*contrast(lambda z: Q(i in z))
        assert gap == sum(v*b[i]*b[j] for (i, j), v in q.items())
        assert all(v == 0 for (i, j), v in q.items() if i == j) == (m == 3)
        estimates = []
        for z in universe:
            values = [Q(y1[i], m) if i in z else Q(y0[i], c) for i in ids]
            estimate = Q(0)
            for (i, j), v in q.items():
                if i == j:
                    continue
                freq = sum((i in w) == (i in z) and (j in w) == (j in z) for w in universe)
                estimate += v*values[i]*values[j]*Q(len(universe), freq)
            estimates.append(estimate)
        assert mean(estimates) == gap-sum(q[i, i]*b[i]**2 for i in ids)
        print('D5 m', m, 'kept', len(keep), '/', len(universe), 'gap', gap,
              'Q00', q[0, 0], 'cross coefficient', 2*q[0, 0]/(m*c),
              'mean off-diagonal HT', mean(estimates))


def effect(data):
    from experiments.observed_effect import run
    z, y = data['train'] == 1, data['re78']
    a, b = y[z], y[~z]
    assert (len(a), len(b)) == (185, 260)
    v, w = a.var(ddof=1)/185, b.var(ddof=1)/260
    se = np.sqrt(v+w)
    df = (v+w)**2/(v*v/184+w*w/259)
    delta = a.mean()-b.mean()
    half = t.isf(.025, df)*se
    obs = table(E/'observed.csv', 'nt')
    assert len(obs) == 1
    close([185, 260, sum(a == 0), sum(b == 0), a.mean(), b.mean(), delta, se, df,
           delta-half, delta+half], list(obs['185',].values()))
    print('D5 USD means %.4f %.4f gap %.4f SE %.4f Welch [%.4f, %.4f]' %
          tuple(1000*np.array([a.mean(), b.mean(), delta, se, delta-half, delta+half])))
    x = standardize(data)
    orig = (x[z].mean(0)-x[~z].mean(0))/np.sqrt(1/185+1/260)
    source = Path('experiments/calibration_sensitivity/results.jsonl')
    records = list(map(json.loads, source.read_text().splitlines()))
    seeds = list(map(str, range(903001, 903031)))
    assert [str(r['seed']) for r in records] == seeds
    checks = table(E/'checks.csv', 'seed family')
    assert len(checks) == 90
    for record in records:
        s = record['seed']
        assert record['sha256'] == digest(RAW) and record['columns'] == COLS
        assert record['streams']['A'] == [s, 2] and record['n'] == 200000
        for f in FAMILIES:
            item = record['rules'][f+'_5']
            rule, ev = item['calibration'], item['A']
            ref = checks[str(s), f]
            assert score(orig, record, f, rule) > rule['t'] and ref['accepted'] == '0'
            close([ev['count'], ev['count']/200000, ev['V']], [ref[k] for k in ['count', 'F', 'V']])
            assert .009 <= ev['F'] <= .011 and ev['V'] <= .18 and ref['passed'] == '1'
    print('D5 original 0/90 accepted, stream A 90/90 pass')
    scenarios = {f'constant{k}': k for k in (-2, 0, 1, 2, 4)}
    for key, k, suffix in product(['re75', 'nodegree'], [-4, 4], ['', '_clip']):
        scenarios[f'{key}_{k}{suffix}'] = k*(2*(data[key] > 0)-1)
    schedules = {}
    for name, h in scenarios.items():
        y1 = np.where(z, y, y+h)
        y0 = np.where(z, y-h, y)
        if name.endswith('_clip'):
            y1, y0 = y1.clip(0), y0.clip(0)
        assert np.array_equal(np.where(z, y1, y0), y)
        schedules[name] = y1, y0
    rows = table(E/'results.csv', 'seed family model')
    means = table(E/'means.csv', 'model family')
    families = ['cr', *FAMILIES]
    assert len(rows) == 1560 and len(means) == 52
    positive = 0
    for name, (y1, y0) in schedules.items():
        ate = (y1-y0).mean()
        risks = {}
        for f in families:
            risks[f] = []
            for s in seeds:
                r = rows[s, f, name]
                close(ate, r['ate'])
                close(float(r['bias'])**2+float(r['variance']), r['mse'])
                risks[f].append(float(r['mse']))
        for f in families:
            ref = means[name, f]
            ci = interval([a-b for a, b in zip(risks[f], risks['floor'])])
            close([mean(risks[f]), *ci], [ref[k] for k in ['mse', 'delta', 'low', 'high']])
            if f in ('sum', 'joint'):
                assert ci[1] < 0 < ci[2]
            if f == 'cr':
                assert ci[0] > 0
                positive += int(ci[1] > 0)
        print('D5', name, 'ATE %.6f MSE cr/floor/joint/sum' % ate,
              ' '.join('%.6f' % mean(risks[f]) for f in families))
    assert positive == 5
    print('D5 results 1560 means 52 OK, 26/26 intervals include 0, CR positive lower 5/13')
    # Original code for one frozen stream, intercept output before any writes.
    first = next(iter(run.records()))
    captured = {}
    run.records = lambda: [first]

    class ReplayDone(Exception):
        pass

    def capture(path, values):
        captured[path.name] = values
        if path.name == 'results.csv':
            # Stop before the 30-seed interval calculation on a single seed.
            raise ReplayDone

    run.write = capture
    try:
        run.run()
    except ReplayDone:
        pass
    for r in captured['results.csv']:
        ref = rows[str(r['seed']), r['family'], r['model']]
        for k in ['ate', 'bias', 'variance', 'mse']:
            close(r[k], ref[k])
    assert len(captured['results.csv']) == 52
    # Direct treated-control means, independent of the centered coefficient formula.
    assigned = assignments(903001, 445, 185)
    d = (assigned @ x/185 - (~assigned) @ x/260)/np.sqrt(1/185+1/260)
    y1, y0 = np.stack(list(schedules.values()), axis=-1)
    errors = assigned @ y1/185 - (~assigned) @ y0/260 - (y1-y0).mean(0)
    for f in families:
        mask = np.ones(len(d), bool)
        if f != 'cr':
            rule = records[0]['rules'][f+'_5']['calibration']
            mask = score(d, records[0], f, rule) <= rule['t']
            assert mask.sum() == int(checks['903001', f]['count'])
        for j, name in enumerate(schedules):
            err = errors[mask, j]
            ref = rows['903001', f, name]
            close([err.mean(), err.var(), np.mean(err**2)], [ref[k] for k in ['bias', 'variance', 'mse']])
    print('D5 seed 903001 original 52 direct 52 OK')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    with tempfile.TemporaryDirectory() as folder:
        snapshot(Path(folder))
        os.chdir(folder)
        sys.path.insert(0, folder)
        data = np.genfromtxt(RAW, names=True, delimiter=',')
        assert len(data) == 445 and np.isin(data['train'], [0, 1]).all()
        assert all(np.isfinite(data[k]).all() for k in data.dtype.names)
        placebo(data)
        enumerate_six()
        effect(data)
