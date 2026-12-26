"""Boundary degenerations. All samples are actual diameter-seven trees."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement as cw
from itertools import product
from math import prod
from random import Random

from brute import MOD, all_trees, colours, interpolate, inv, kernel, mul, tree
from layers import coeffs
from trees import Side, normalized_star, size, z


def dd(T):
    h, d, edges = kernel(T)
    return Counter(tuple(sorted((d[i] + h[i], d[j] + h[j]))) for i, j in edges)


def standard(T, a, b, y):
    """Interpolate at nonsingular e and then read the Taylor coefficients."""
    # Powers of X and V total at most |K|, those of Z at most sum(h).
    # g is affine in e. No endpoint is evaluated at the singular limit.
    return interpolate(
        [colours(T, a * e - 1, b * e - 1, y, 1 + e) for e in range(1, size(T) + 2)], 1
    )


def centre_tests():
    n = 0
    for y in range(1, 10):
        A = Side(((1,),), (), 1)
        B = Side(((2, 2),), (), y)
        C = Side((), ((1, ()), (y, (2,))))
        D = Side(((2,),), (), 1)
        v = dd(tree(A, B))
        v.subtract(dd(tree(C, D)))
        assert {ij: r for ij, r in v.items() if r} == {(1, 1): 1, (2, 2): 1, (1, 2): -2}
        # The vector derivative vanishes at the uniform point. The
        # complete star polynomials need not coincide away from it.
        delta = normalized_star(A, B, 3, 0)[0] - normalized_star(C, D, 3, 0)[0]
        assert delta == (z(1) - z(2)) * (z(y) - z(1))
        n += 1
    # Integral residue at the coincident pole k=p=1.
    for x, l in product(range(1, 16), range(2, 19)):
        if Q(1, l - 1).denominator == 1:
            assert l == 2
            assert Q(1, x * (x + 1)) != Q(1 - l, x + 1) + Q(l - 1, x + 1)
    # The vector residue has n+1 required nonzero coordinates, including y.
    vectors = 0
    for r in range(2, 9):
        for k in range(r + 1, 30):
            nums = tuple(range(2, r + 1)) + (k,)
            c = coeffs(nums)
            for p in (1,) + nums:
                vec = [c[j] * (-p) ** (j - 1) for j in range(1, r + 1)]
                assert all(vec) and sum(vec)
                vectors += 1
    print(
        "identity ambiguity:",
        n,
        "first-order ties distinguished by the degree table,",
        vectors,
        "full vector supports",
    )


def derivative_sign():
    count = 0
    for d in range(1, 10):
        for y in (Q(3, 2), Q(2), Q(7)):
            tau = Q(y ** (d + 1) - 1, y**d - 1)
            fp = y**d * (1 - y) / (tau - 1) ** 2
            f = lambda p: 1 + (y - tau) * y**p / (tau - 1)
            assert fp < 0 and f(d) == 0 and all(f(j) > 0 for j in range(d))
            assert -1 / fp > 0 and f(d - 1) / fp < 0
            count += 1
    print("signed residues:", count, "poles checked over Q")


def first_cancellation():
    rng = Random(249)
    a, b, y = 43, 53, 7
    D = y * b - a
    count = 0

    def randomrow(k):
        return tuple(rng.randint(1, 4) for _ in range(k))

    def A(c, s):
        return mul(s - i for i in c)

    for i in range(55):
        m = i % 4
        q = i // 4 % 4
        if q + m == 0:
            q = 1
        U = tuple(randomrow(rng.randint(1, 3)) for _ in range(1 + i % 3))
        W = tuple(randomrow(rng.randint(1, 3)) for _ in range(1 + (i // 3) % 2))
        I = tuple((rng.randint(1, 4), randomrow(rng.randint(1, 3))) for _ in range(m))
        left = Side(U, (), 2)
        J = randomrow(q)
        right = Side(W, I + tuple((l, ()) for l in J), 3)
        order = q + sum(len(c) for _, c in I) + 1
        vals = standard(tree(left, right), a, b, y)
        n1 = sum(len(t) == 1 for t in U)
        total = sum(t[0] for t in U if len(t) == 1)
        eta = n1 - left.label - (y - 1) * total * inv(D)
        coeff = (a + eta) * A(J, a) - (b + eta) * pow(y, m + q, MOD) * A(J, b)
        coeff *= D ** len(U + W) * (y - 1) ** sum(map(len, U + W))
        coeff *= mul(A(c, a) - pow(y, len(c), MOD) * A(c, b) for _, c in I)
        assert not any(vals[:order]) and vals[order] == coeff % MOD, (
            i,
            left,
            right,
            order,
            vals[: order + 1],
            coeff % MOD,
        )
        # The rival with a bare centre and only one positive child.
        if m == 0:
            L = randomrow(q + 1)
            x = Side((), ((2, L),) + tuple((1, ()) for _ in range(i % 3)))
            t = Side(W, (), 1)
            vals = standard(tree(x, t), a, b, y)
            other = A(L, a) - pow(y, q, MOD) * A(L, b)
            other *= D ** (1 + len(W)) * (y - 1) ** (i % 3 + 1 + sum(map(len, W)))
            assert not any(vals[: q + 1]) and vals[q + 1] == other % MOD
        count += 1
    print("vanishing first layer:", count, "instances and 14 rival placements")


def top_head(half, w):
    u = -w
    forms = [sum(w + z(i) for i in r) for r in half.zero]
    return sum(
        a * prod(u + w + z(half.label + j) for j in range(k)) for k, a in enumerate(coeffs(forms))
    )


def head_check():
    rng = Random(67)
    branches = [t for n in (1, 2, 3) for t in cw(range(1, 5), n)]
    count = 0
    # Equality of complete polynomials entails equality of these fingerprints.
    for r in (2, 3, 4):
        seen = set()
        choices = branches if r < 4 else branches[:15]
        probes = [
            (rng.randrange(3, 80), [0] + [rng.randrange(1, 100) for _ in range(9)])
            for _ in range(3)
        ]
        tests = [[sum(v[l] for l in L) for L in choices] for _, v in probes]
        for h in range(1, 5):
            shift = []
            for u, v in probes:
                a = [1]
                for k in range(r):
                    a.append(a[-1] * (u + v[h + k]))
                shift.append(a)
            for group in cw(range(len(choices)), r):
                key = tuple(
                    sum(x * y for x, y in zip(coeffs([f[i] for i in group]), g))
                    for f, g in zip(tests, shift)
                )
                assert key not in seen
                seen.add(key)
                count += 1
    # Check the normalization on the actual tree, including products.
    total = 0
    for n, a, b in all_trees(13):
        if a.label and b.label:
            assert normalized_star(a, b, 5, 0)[0] == top_head(a, 5) * top_head(b, 5)
            total += 1
    print(
        "unknown positive head:",
        count,
        "distinct recovery signatures,",
        total,
        "true-tree layers",
    )


def zero_leading():
    """Ordinary/marked ties on a child, keeping the next layer on a blank side."""
    rng = Random(437)
    lmb, w = 13, 19

    def A(c, s):
        return mul(s - i for i in c)

    def L(c):
        return (pow(lmb, len(c), MOD) - A(c, lmb)) % MOD

    def row(k):
        return tuple(rng.randint(1, 4) for _ in range(k))

    cases = tied = next_level = deep = 0
    for i in range(36):
        p = i % 3 + 1
        m = (i // 3) % 3
        ca = () if i % 2 == 0 else (2,)
        cb = () if i % 5 == 0 else (1,)
        za = (row(p + 1 + (i // 4) % 2), row(p + 2)) if i % 4 < 2 else (row(p),)
        zb = (row(p), row(1 if i % 6 < 3 else p + 1))
        positive = tuple((2, row(2)) for _ in range(m))
        a = Side(za, tuple((u, ()) for u in ca), 3)
        b = Side(zb, tuple((u, ()) for u in cb) + positive, 1)
        T = tree(a, b)
        full = za + zb
        high = sum(len(c) > p for c in full)
        k = len(kernel(T)[0]) - 2
        N = len(ca) + len(cb) + sum(len(c) for _, c in positive) + sum(min(len(c), p) for c in full)

        def side(C, zero, positive_n):
            ans = A(C, lmb) * mul(w + L(c) for c in zero if len(c) == p)
            if not positive_n and all(len(c) >= p for c in zero):
                ans -= pow(lmb, len(C), MOD) * w ** sum(len(c) == p for c in zero)
            return ans % MOD

        target = (
            side(ca, za, 0)
            * side(cb, zb, m)
            * w**high
            * mul(L(c) for c in full if len(c) < p)
            * mul(L(c) for _, c in positive)
        ) % MOD
        extra = not ca and min(map(len, za)) > p
        vals0 = []
        vals1 = []
        # Each monomial in the forest-colouring expansion uses at most |K|
        # vertex or edge variables, in addition to original leaf powers.
        for y in range(2, 2 + 2 * (k + 2) + 1):
            vals = []
            for e in range(1, (p + 1) * (k + 2) + sum(kernel(T)[0]) + 2):
                X = -1 + y * lmb * e
                V = -1 + (1 + e) * lmb * e + w * e ** (p + 1)
                vals.append(colours(T, X, V, y, 1 + e))
            co = interpolate(vals, 1)
            assert not any(co[:N])
            vals0.append(co[N])
            vals1.append(co[N + 1])
            if extra and not m and min(map(len, za)) >= p + 2:

                def D(r):
                    return A(r, y * lmb) - y ** len(r) * A(r, lmb)

                f = w * (y - 1) ** p
                small = [r for r in zb if len(r) < p]
                same = [r for r in zb if len(r) == p]
                c0 = mul(D(r) for r in small)
                c0 *= (y * w) ** high * (y - 1) ** sum(len(r) for r in full if len(r) > p)
                s = (y * lmb - a.label) * A(cb, y * lmb) * mul(D(r) + y * f for r in same)
                t = (
                    (lmb - a.label)
                    * y ** (len(cb) + len(small) + len(same))
                    * A(cb, lmb)
                    * mul(D(r) + f for r in same)
                )
                assert co[N + 1] == c0 * (s - t) % MOD
                deep += 1
        a0 = interpolate(vals0, 2)
        assert not any(a0[k + 1 :]) and a0[k] == target, (i, a0[k], target)
        if extra and m:
            r = sum(len(c) == p for c in zb)
            S = sum(L(c) for c in za if len(c) == p + 1)
            pref = mul(L(c) for c in zb if len(c) < p) * mul(L(c) for _, c in positive)
            x = A(cb, lmb) * ((lmb - a.label) * w - S) * mul(w + L(c) for c in zb if len(c) == p)
            if m == 1 and min(map(len, zb)) >= p:
                x -= lmb ** (len(cb) + 1) * w ** (r + 1)
                tied += 1
            n1 = interpolate(vals1, 2)
            assert n1[k] == (-(w ** (high - 1)) * pref * x) % MOD, (i, n1[k])
            next_level += 1
        cases += 1
    assert tied and next_level > tied
    print(
        "size-filter extraction:",
        cases,
        "cases, next order",
        next_level,
        "ties",
        tied,
        "deep samples",
        deep,
    )


def run():
    derivative_sign()
    centre_tests()
    first_cancellation()
    head_check()
    zero_leading()


if __name__ == "__main__":
    run()
