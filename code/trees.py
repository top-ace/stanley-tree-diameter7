"""Exact edge-cut computations for small diameter-seven examples.

A side has a centre with 'label' original leaves, zero branches (each a
tuple of positive leaf labels), and positive branches (root label, tuple
of leaves). A positive branch with an empty tuple is a direct kernel leaf.
The cut recursion only sees the unlabelled tree, including original leaves.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, prod


@dataclass(frozen=True)
class Side:
    zero: tuple
    pos: tuple = ()
    label: int = 0

    def branches(self):
        return tuple((0, row) for row in self.zero) + self.pos

    def degree(self):
        return len(self.zero) + len(self.pos)  # Kernel degree minus one.

    def positive_labels(self):
        labels = [self.label] if self.label else []
        for h, row in self.branches():
            if h:
                labels.append(h)
            labels.extend(row)
        return tuple(labels)


def tree(left, right):
    """Grow the original tree, represented by children of a chosen root."""

    def grow(side):
        assert side.label >= 0 and any(row for _, row in side.branches())
        children = [()] * side.label
        for h, row in side.branches():
            assert h >= 0 and (h or row) and all(x > 0 for x in row)
            children.append(((),) * h + tuple(((),) * x for x in row))
        return tuple(children)

    # Check both height and diameter without assuming the supplied centre.
    def walk(node):
        heights, diameters = [0, 0], [0]
        for child in node:
            height, diameter = walk(child)
            heights.append(1 + height)
            diameters.append(diameter)
        heights.sort()
        return heights[-1], max(max(diameters), sum(heights[-2:]))

    result = grow(left) + (grow(right),)
    assert walk(result)[1] == 7
    return result


def size(node):
    return 1 + sum(map(size, node))


def kernel(root):
    """Remove all original leaves in one pass and return (h, d, edges)."""
    h, degree, edges = [], [], []

    def visit(node, parent):
        i = len(h)
        h.append(node.count(()))
        degree.append(len(node) - h[i] - int(parent is None))
        if parent is not None:
            edges.append((parent, i))
        for child in node:
            if child:
                visit(child, i)

    visit(root, None)
    return h, degree, edges


def cut_polynomial(root, weights, cutoff):
    """Sum products of component weights, truncated above 'cutoff'.

    Each coefficient is an integer. A closed component of size j contributes
    weights[j] in ascending powers of the test variable. The only open
    component contains the current root. A record with open size zero
    means the edge to the parent is cut and all components are closed.
    """

    def add_product(out, a, b):
        if len(a) > len(b):
            a, b = b, a
        n = min(cutoff + 1, len(a) + len(b) - 1)
        if len(out) < n:
            out.extend([0] * (n - len(out)))
        for i, u in enumerate(a):
            if u:
                for j in range(min(n - i, len(b))):
                    if b[j]:
                        out[i + j] += u * b[j]

    @lru_cache(None)
    def solve(node):
        states = {1: [1]}
        for child in node:
            other = solve(child)
            merged = {}
            for i, a in states.items():
                for j, b in other:
                    add_product(merged.setdefault(i + j, []), a, b)
            states = merged
        closed = []
        for i, a in states.items():
            add_product(closed, a, weights[i])
        return tuple(states.items()) + ((0, closed),)

    result = dict(solve(root))[0]
    solve.cache_clear()
    return tuple(result + [0] * (cutoff + 1 - len(result)))


def Y(i):
    """Small deterministic positive test values. Ψ(1)=0 is separate."""
    assert i > 0
    return 2 + (13 * i * i + 7 * i + 5) % 29


def z(i):
    return Q(Y(i + 1), Y(i))


@lru_cache(None)
def star_coefficients(left, right, w):
    """Full unnormalised U after star inversion, variable v=1/t."""
    root = tree(left, right)
    n = size(root)
    # p_j = -w^j + v sum_i binom(j-1,i) w^(j-1-i) Y_i
    # Every component supplying v has at least two vertices.
    weights = [None]
    for j in range(1, n + 1):
        coefficient = sum(comb(j - 1, i) * w ** (j - 1 - i) * Y(i) for i in range(1, j))
        weights.append((-(w**j), coefficient))
    return cut_polynomial(root, weights, n // 2)


def normalizer(left, right):
    labels = left.positive_labels() + right.positive_labels()
    return len(labels), prod(map(Y, labels))


def normalized_star(left, right, w, shift=2):
    """Return the coefficients in t after division by all positive stars."""
    r, scale = normalizer(left, right)
    raw = star_coefficients(left, right, w)
    assert not any(raw[r + shift + 1 :])
    return [Q(raw[i], scale) if i < len(raw) else Q(0) for i in range(r + shift, -1, -1)]


def sanity():
    """Cross-check the recurrence by literal edge subsets on a tiny tree."""
    left, right = Side(((1,),), ((1, (1,)),)), Side(((1,),))
    root = tree(left, right)
    n = size(root)
    edges = []

    def visit(node, i):
        for child in node:
            j = len(edges) + 1
            edges.append((i, j))
            visit(child, j)

    visit(root, 0)
    weights = [None] + [(i * i - 7, 3 * i + 1) for i in range(1, n + 1)]
    direct = [0] * (n + 1)
    for mask in range(1 << len(edges)):
        # Treat connected components as blocks in a set partition.
        ids = list(range(n))
        for k, (a, b) in enumerate(edges):
            if mask >> k & 1:
                old, new = ids[b], ids[a]
                ids = [new if j == old else j for j in ids]
        poly = [1]
        for block in sorted(set(ids)):
            a, b = weights[ids.count(block)]
            poly = [a * u + b * v for u, v in zip(poly + [0], [0] + poly)]
        for i, coefficient in enumerate(poly):
            direct[i] += coefficient
    assert cut_polynomial(root, weights, n) == tuple(direct)
    print(f"Cut recurrence: {1 << len(edges)} literal subforests of a {n}-vertex tree.")
