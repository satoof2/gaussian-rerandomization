"""Exact joint balance tests and uniform sampling of labelled treated subsets."""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import lcm
from operator import index


def _inverse(gram):
    """Gauss-Jordan elimination on a positive definite integer Gram matrix."""
    d = len(gram)
    rows = [list(map(Fraction, row)) + [Fraction(i == j) for j in range(d)]
            for i, row in enumerate(gram)]
    for j in range(d):
        pivot = rows[j][j]
        if not pivot:
            raise ValueError("centered covariates must have full column rank")
        rows[j] = [v / pivot for v in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [a - row[j] * b for a, b in zip(row, rows[j])]
    return [row[d:] for row in rows]


def _quadratic_test(matrix, bound):
    """Clear denominators once, retaining the closed boundary."""
    scale = lcm(bound.denominator, *(v.denominator for row in matrix for v in row))
    terms = [(i, j, int(scale * v) * (1 if i == j else 2))
             for i, row in enumerate(matrix) for j, v in enumerate(row) if j <= i and v]
    limit = int(scale * bound)
    return lambda b: sum(c * b[i] * b[j] for i, j, c in terms) <= limit


class Design:
    """Raw integer rows. Supply rational thresholds, e.g. '0.6' or Fraction(3, 5)."""

    def __init__(self, rows, treated, x, y):
        rows = tuple(tuple(map(index, row)) for row in rows)
        self.n, self.m = len(rows), index(treated)
        if not 0 < self.m < self.n:
            raise ValueError("both groups must be nonempty")
        if not rows[0] or any(len(row) != len(rows[0]) for row in rows):
            raise ValueError("expected a rectangular matrix with at least one column")
        x, y = Fraction(x), Fraction(y)
        if min(x, y) < 0:
            raise ValueError("thresholds must be nonnegative")

        # b = sum of these rows over treated labels, C = N * centered cross-product.
        totals = tuple(map(sum, zip(*rows)))
        self.zero = (0,) * len(totals)
        self.rows = tuple(tuple(self.n * a - t for a, t in zip(row, totals))
                          for row in rows)
        columns = list(zip(*self.rows))
        gram = [[sum(a*b for a, b in zip(u, v)) // self.n for v in columns]
                for u in columns]
        factor = Fraction(self.m * (self.n - self.m), self.n - 1)
        self._x = _quadratic_test(_inverse(gram), x * factor)
        diagonal = [[Fraction(int(i == j), row[i]) for j in range(len(row))]
                    for i, row in enumerate(gram)]
        self._y = _quadratic_test(diagonal, y * factor)

    def accepts_sum(self, b):
        return self._x(b) and self._y(b)

    def accepts(self, labels):
        """For an m-subset of 0-based labels."""
        return self.accepts_sum(tuple(map(sum, zip(*(self.rows[i] for i in labels)))))

    def reject(self, rng, max_trials=100_000):
        """Return a sorted subset and trial count. A timeout does not prove emptiness."""
        for trial in range(1, max_trials + 1):
            labels = rng.sample(range(self.n), self.m)
            if self.accepts(labels):
                return tuple(sorted(labels)), trial
        raise TimeoutError("no acceptance within trial budget")


@dataclass(frozen=True, slots=True)
class Node:
    count: int
    skip: Node | None = None
    take: Node | None = None

    def unrank(self, rank):
        """Follow the conditional branch probabilities using one uniform integer."""
        rank = index(rank)
        if not 0 <= rank < self.count:
            raise IndexError("rank outside the accepted set")
        labels = []
        node = self
        i = 0
        while node.skip or node.take:
            left = node.skip.count if node.skip else 0
            if rank < left:
                node = node.skip
            else:
                rank -= left
                labels.append(i)
                node = node.take
            i += 1
        return tuple(labels)

    def draw(self, rng):
        if not self.count:
            raise ValueError("no acceptable allocation")
        return self.unrank(rng.randrange(self.count))


def completions(design):
    """Build a DAG of viable branches, merging equivalent suffix problems."""
    leaf = Node(1)

    @cache
    def visit(i, remaining, b):
        if remaining == 0:
            return leaf if design.accepts_sum(b) else None
        skip = visit(i+1, remaining, b) if remaining < design.n - i else None
        new_sum = tuple(a + v for a, v in zip(b, design.rows[i]))
        take = visit(i+1, remaining-1, new_sum)
        if not skip and not take:
            return None
        return Node((skip.count if skip else 0) + (take.count if take else 0), skip, take)

    root = visit(0, design.m, design.zero)
    visit.cache_clear()
    del visit  # Break the recursive closure after releasing the state table.
    return root or Node(0)
