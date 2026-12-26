"""Generate unlabelled diameter-seven trees and check invariant extractions.

The generator uses only height and unordered multisets. A second, literal
edge-subset loop checks all coefficients on the smaller instances.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb
from random import Random

from trees import Side, kernel, size, tree

MOD = 1000000007


def inv(a):
    return pow(a, -1, MOD)


def mul(xs):
    a = 1
    for x in xs:
        a = a * x % MOD
    return a


def edges(node):
    out = []

    def visit(t, i):
        for s in t:
            j = len(out) + 1
            out.append((i, j))
            visit(s, j)

    visit(node, 0)
    return out


def literal(node):
    """Ordinary U in the component-size basis; visit each edge mask once."""
    es = edges(node)
    n = len(es) + 1
    out = Counter()
    for mask in range(1 << len(es)):
        a = [1] * n
        parts = []
        # DFS numbering means each parent is earlier than its descendants.
        for i, j in reversed(es):
            if mask >> (j - 1) & 1:
                a[i] += a[j]
            else:
                parts.append(a[j])
        parts.append(a[0])
        out[tuple(sorted(parts))] += 1
    return out


def evaluator(p, cache=2048):
    """Open-root recurrence at numerical component weights p[j]."""

    @lru_cache(cache)
    def dp(t):
        a = [0, 1]
        for s in t:
            b = dp(s)
            c = [0] * (len(a) + len(b) - 1)
            for i in range(1, len(a)):
                ai = a[i]
                for j, bj in enumerate(b):
                    c[i + j] += ai * bj
            a = [x % MOD for x in c]
        a[0] = sum(x * y for x, y in zip(a, p)) % MOD
        return tuple(a)

    return lambda node: dp(node)[0]


def power_sub(X, V, Y, Z, n):
    """Three-colour substitution made before the two prunings."""
    a = Y * inv(1 - Y) % MOD
    b = X * inv(V * Y - X) % MOD
    r = (V * Y - X) * inv(1 - Y) % MOD
    u = (Z - 1) * inv(r - Z) % MOD
    v = r * u % MOD
    c = (a * u + b * v - 1) % MOD
    p = [0] + [
        (a * pow(u, k, MOD) + b * pow(v, k, MOD) + c * (-1) ** k) % MOD for k in range(1, n + 1)
    ]
    assert p[1] == 1

    def factor(k, leaves):
        return pow(a * u, k, MOD) * pow(1 + u, leaves, MOD) * pow(Y, 1 - k, MOD) % MOD

    return p, factor


def colours(node, X, V, Y, Z, literal_sum=False):
    h, d, es = kernel(node)
    g = (Y * (1 + V) - Z * (1 + X)) * inv(Z - 1) % MOD
    wt = [
        [1, X * pow(Y, i, MOD) * pow(Z, j, MOD) % MOD]
        + ([g * pow(Y, i, MOD) % MOD] if j == 0 else [])
        for i, j in zip(d, h)
    ]
    edge = ((1, 1, 1), (1, V * inv(X) % MOD, inv(Y)), (1, inv(Y), -(Y + X) * inv(Y * g) % MOD))
    if literal_sum:
        return (
            sum(
                mul(w[a] for w, a in zip(wt, t)) * mul(edge[t[i]][t[j]] for i, j in es)
                for t in product(*(range(len(w)) for w in wt))
            )
            % MOD
        )
    for i, j in reversed(es):
        for r in range(len(wt[i])):
            wt[i][r] = wt[i][r] * sum(u * v for u, v in zip(edge[r], wt[j])) % MOD
    return sum(wt[0]) % MOD


def families(limit):
    """Nonisomorphic height-exactly-three halves grouped by order."""

    def parts(weight, start=2):
        if weight == 0:
            yield ()
        for x in range(start, weight + 1):
            for tail in parts(weight - x, x):
                yield (x - 1,) + tail

    choices = [(1, None)]
    for r in range(2, limit):
        for h in range(r):
            choices.extend((r, (h, row)) for row in parts(r - 1 - h))

    def fill(rem, start, deep):
        if not rem and deep:
            yield ()
        for i in range(start, len(choices)):
            a, t = choices[i]
            if a > rem:
                break
            for rest in fill(rem - a, i, deep or bool(t and t[1])):
                yield (t,) + rest

    out = {}
    for n in range(4, limit + 1):
        out[n] = [
            Side(
                tuple(t[1] for t in f if t and not t[0]),
                tuple(t for t in f if t and t[0]),
                f.count(None),
            )
            for f in fill(n - 1, 0, False)
        ]
    return out


def all_trees(nmax):
    sides = families(nmax - 4)
    for n in range(8, nmax + 1):
        for i in range(4, n // 2 + 1):
            a, b = sides[i], sides[n - i]
            pairs = combinations_with_replacement(a, 2) if i + i == n else product(a, b)
            for left, right in pairs:
                yield n, left, right


def check_pruning(node, k, d, es, full):
    """Independent vertex sum in the two-colour model at the first degeneration."""
    n = size(node)
    h = k
    H = [i for i, j in enumerate(d) if j]
    leaves = [[] for _ in h]
    for i, j in es:
        if not d[j]:
            leaves[i].append(h[j])
        if not d[i]:
            leaves[j].append(h[i])
    a, b = 37, 43
    level = n - len(H)
    expected = pow(a, sum(h), MOD)
    for i in H:
        expected *= mul(a - l for l in leaves[i]) - pow(a * inv(b), d[i], MOD) * mul(
            b - l for l in leaves[i]
        )
        expected %= MOD
    # Interpolate the unpruned U value. Y=(a/b)(1+e), so the whole
    # vertex polynomial has degree <= 2n-2.
    vals = []
    for e in range(1, 2 * n):
        X, V, Y = a * e - 1, b * e - 1, a * (1 + e) * inv(b) % MOD
        A, B = Y * inv(1 - Y) % MOD, X * inv(V * Y - X) % MOD
        t = (V * Y - X) * inv(1 - Y) % MOD
        p = [0] + [(A + B * pow(t, j, MOD)) % MOD for j in range(1, n + 1)]
        raw = sum(c * mul(p[j] for j in part) for part, c in full.items())
        vals.append(raw * pow(A, -n, MOD) * pow(Y, n - 1, MOD) % MOD)
    coeffs = interpolate(vals, 1)
    assert not any(coeffs[:level]) and coeffs[level] == expected


def interpolate(values, start=0):
    y = list(values)
    out = [0] * len(y)
    base = [1]
    for i in range(len(out)):
        for j, x in enumerate(base):
            out[j] = (out[j] + x * y[0]) % MOD
        y = [(b - a) % MOD for a, b in zip(y, y[1:])]
        base = [((a - (i + start) * b) * inv(i + 1)) % MOD for a, b in zip([0] + base, base + [0])]
    return out


def expected_counts(limit):
    """Independent Euler transform for rooted trees of bounded height."""
    a = [0, 1] + [0] * (limit - 1)
    for _ in range(3):
        b = [0, 1] + [0] * (limit - 1)
        for m in range(1, limit):
            if not a[m]:
                continue
            temp = b.copy()
            for i, v in enumerate(b):
                if v:
                    for k in range(1, (limit - i) // m + 1):
                        temp[i + k * m] += v * comb(a[m] + k - 1, k)
            b = temp
        before, a = a, b
    c = [u - v for u, v in zip(a, before)]
    return {
        n: (sum(c[i] * c[n - i] for i in range(n + 1)) + (c[n // 2] if n % 2 == 0 else 0)) // 2
        for n in range(8, limit + 1)
    }


def run(limit=17, literal_limit=12):
    rng = Random(9017)
    X, V, Y, Z = 3, 5, 7, 11
    weights, factor = power_sub(X, V, Y, Z, limit)
    raw = evaluator(weights)
    test = evaluator([0] + [rng.randrange(1, MOD) for _ in range(limit)])
    seen, counts, masks, classes = set(), Counter(), 0, Counter()
    for n, left, right in all_trees(limit):
        if not counts[n]:
            seen = set()
        t = tree(left, right)
        h, d, es = kernel(t)
        assert size(t) == n
        v = raw(t)
        assert v == colours(t, X, V, Y, Z) * factor(len(h), sum(h)) % MOD
        # Distinct values are rigorous separation witnesses, even over F_p.
        key = v, test(t)
        assert key not in seen, (n, left, right)
        seen.add(key)
        counts[n] += 1
        if not left.label and not right.label:
            nu = 1 + int(bool(left.zero and right.zero))
        else:
            nu = int(bool((not left.label and left.zero) or (not right.label and right.zero)))
        classes[nu] += 1
        if n <= literal_limit:
            full = literal(t)
            assert v == sum(c * mul(weights[i] for i in part) for part, c in full.items()) % MOD
            assert sum(full.values()) == 1 << (n - 1)
            assert colours(t, X, V, Y, Z, True) == colours(t, X, V, Y, Z)
            check_pruning(t, h, d, es, full)
            masks += sum(full.values())
    assert counts == expected_counts(limit)
    print(
        "diameter 7:",
        dict(counts),
        "total",
        sum(counts.values()),
        "matching classes",
        dict(classes),
    )
    print(
        "edge masks",
        masks,
        "through order",
        literal_limit,
        "including first pruning and all kernel colours",
    )


if __name__ == "__main__":
    import sys

    if "--extended" in sys.argv:
        run(22, 14)
    else:
        run()
