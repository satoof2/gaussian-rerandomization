"""Compare full-vector samples against direct rejection and reference quadrature."""
import platform
from statistics import median
from time import perf_counter

import numpy as np
import scipy
from scipy.special import gammainc
from scipy.stats import ks_2samp, kstest

from experiments.reference.integral import WEIGHTS, X, Y, integrate
from .sampler import sample


SIZE, REPEATS, SEED = 25_000, 5, 20261212
LAM = np.repeat(np.array(WEIGHTS, float), 2)


def reference(x, y):
    f, *g, loss, vmax = map(float, integrate(WEIGHTS, x, y, 50, 32))
    return f, np.array(g) / (2 * f), loss, vmax


def assess(vectors, x, y, ratios, joint):
    """Check original-coordinate vectors, not proposal directions."""
    xi = vectors / np.sqrt(LAM)
    r = (xi * xi).reshape(len(xi), 3, 2).sum(axis=2)
    xx = r.sum(axis=1)
    yy = (vectors * vectors).sum(axis=1)
    s = yy / xx
    pit = gammainc(3, xx / 2) / gammainc(3, np.minimum(x, y / s) / 2)
    rect = (xx <= .8 * x) & (yy <= .75 * y)
    cov = np.cov(xi, rowvar=False, ddof=0)
    cov_error = np.max(np.abs(cov - np.diag(np.repeat(ratios, 2))))
    v = r.mean(axis=0) / 2
    v_se = r.std(axis=0, ddof=1) / (2 * np.sqrt(len(xi)))
    actual_v = np.linalg.eigvalsh(cov)[-1]
    print("  violations", np.count_nonzero((xx > x) | (yy > y)),
          "max_abs_mean_xi %.7f max_abs_cov_error_xi %.7f" %
          (np.max(np.abs(xi.mean(axis=0))), cov_error))
    print("  v", v, "SE", v_se)
    print("  L %.8f SE %.8f V_block %.8f V_full %.8f" %
          (yy.mean(), yy.std(ddof=1) / np.sqrt(len(xi)), v.max(), actual_v))
    print("  rectangle %.6f target %.6f SE %.6f radial_PIT_KS %.6f" %
          (rect.mean(), joint, np.sqrt(joint * (1 - joint) / len(xi)),
           kstest(pit, "uniform").statistic))
    # An oblique signed projection probes signs and dependence beyond X,Y.
    return {"X": xx, "Y": yy, "Y/X": s, "projection": xi.sum(axis=1)/np.sqrt(LAM.size)}


def compare(name, x_text, y_text, seed):
    x, y = float(x_text), float(y_text)
    p, ratios, loss, vmax = reference(x_text, y_text)
    joint = reference(str(.8*x), str(.75*y))[0] / p
    envelope = gammainc(3, min(x, y / min(LAM)) / 2)
    print(f"\n{name} x={x} y={y} seed={seed}")
    print("reference F %.12g v" % p, ratios, "L %.8f V %.8f" % (loss, vmax))
    projections = {}
    for j, method in enumerate(("reject", "direction")):
        times = []
        for i in range(REPEATS):
            start = perf_counter()
            rng = np.random.default_rng(seed + j * REPEATS + i)
            result = sample(LAM, x, y, SIZE, rng, method=method)
            times.append(1000 * (perf_counter() - start))
            if i == 0:
                first = result
        print(method, "total_ms", np.round(times, 3), "median_ms %.3f" % median(times))
        print("  first accepted/proposed %d/%d rate %.7f expected %.7f" %
              (first.accepted, first.proposed, first.accepted / first.proposed,
               p if method == "reject" else p / envelope))
        projections[method] = assess(first.vectors, x, y, ratios, joint)
    for key, values in projections["reject"].items():
        print("two_sample_KS", key, "%.6f" %
              ks_2samp(values, projections["direction"][key]).statistic)


if __name__ == "__main__":
    print(platform.platform(), "Python", platform.python_version(),
          "NumPy", np.__version__, "SciPy", scipy.__version__)
    print("size", SIZE, "repeats", REPEATS, "eigenvalues", LAM)
    compare("pilot", X, Y, SEED)
    compare("loose", "8", "7", SEED + 2 * REPEATS)
