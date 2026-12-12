"""Sample D conditional on D' Sigma^{-1} D <= x and D'D <= y."""
from operator import index
from typing import NamedTuple

import numpy as np
from scipy.special import gammainc, gammaincinv


class Sample(NamedTuple):
    vectors: np.ndarray
    proposed: int
    accepted: int  # includes the unused tail of the last batch


def sample(eigenvalues, x, y, size, rng, *, method="direction", basis=None,
           batch_size=8192, max_proposals=10_000_000):
    """Return independent conditional vectors in rows, plus proposal counts.

    Give one eigenvalue per coordinate. Columns of basis are the corresponding
    orthonormal eigenvectors (identity by default). Use +inf to drop a bound.
    rng is a numpy.random.Generator. No partial output on budget exhaustion.
    """
    lam = np.asarray(eigenvalues, dtype=float)
    if lam.ndim != 1 or not lam.size or not np.all(np.isfinite(lam) & (lam > 0)):
        raise ValueError("expected a nonempty vector of positive finite eigenvalues")
    d = lam.size
    if basis is not None:
        basis = np.asarray(basis, dtype=float)
        if (basis.shape != (d, d) or not np.isfinite(basis).all()
                or not np.allclose(basis.T @ basis, np.eye(d), atol=1e-12, rtol=1e-12)):
            raise ValueError("basis must have orthonormal columns")
    x, y = float(x), float(y)
    size, batch_size, max_proposals = map(index, (size, batch_size, max_proposals))
    if not (x > 0 and y > 0 and size >= 0 and batch_size > 0 and max_proposals > 0):
        raise ValueError("need positive bounds and budgets and nonnegative size")
    if method not in ("direction", "reject"):
        raise ValueError("method must be direction or reject")
    if size > max_proposals:
        raise TimeoutError("requested sample exceeds the proposal budget")
    if size == 0:
        return Sample(np.empty((0, d)), 0, 0)

    if method == "direction":
        # Bound C_d(min(x,y/s)) for all Rayleigh quotients s.
        low, high = float(lam.min()), float(lam.max())
        envelope = gammainc(d / 2, min(x, y / low) / 2)
        if not envelope > 0:
            raise FloatingPointError("direction envelope underflow")
    out = np.empty((size, d))
    written = proposed = accepted = 0
    while written < size:
        count = min(batch_size, max_proposals - proposed)
        if count == 0:
            raise TimeoutError(f"accepted {accepted} of {proposed} proposals, need {size}")
        g = rng.standard_normal((count, d))
        squares = g * g
        radius2 = squares.sum(axis=1)
        weighted = np.einsum("ij,j->i", squares, lam)
        proposed += count

        if not np.all(np.isfinite(weighted) & (weighted > 0)):
            raise FloatingPointError("unrepresentable weighted squared norm")
        if method == "reject":
            keep = (radius2 <= x) & (weighted <= y)
        else:
            # g / ||g|| is uniform on the sphere. Its length will be replaced.
            if np.any(radius2 == 0):
                raise FloatingPointError("unrepresentable direction")
            s = np.clip(weighted / radius2, low, high)
            mass = gammainc(d / 2, np.minimum(x, y / s) / 2)
            if not np.all(mass > 0):
                raise FloatingPointError("direction probability underflow")
            keep = rng.random(count) < mass / envelope

        idx = np.flatnonzero(keep)
        accepted += idx.size
        idx = idx[:size - written]
        chosen = g[idx]
        if method == "direction" and idx.size:
            # Draw the truncated chi-square quantile only for retained rows.
            u = rng.random(idx.size) * mass[idx]
            if not np.all((u > 0) & (u < 1)):
                raise FloatingPointError("truncated quantile outside (0,1)")
            r2 = 2 * gammaincinv(d / 2, u)
            if not np.all(np.isfinite(r2) & (r2 > 0)):
                raise FloatingPointError("unrepresentable squared radius")
            chosen *= (np.sqrt(r2) / np.sqrt(radius2[idx]))[:, None]
        out[written:written + idx.size] = chosen
        written += idx.size

    out *= np.sqrt(lam)
    if basis is not None:
        out = out @ basis.T
    return Sample(out, proposed, accepted)
