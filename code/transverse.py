"""Third-colour subsets, transverse coefficients and degenerate four-vertex paths."""

from collections import Counter
from itertools import product
from math import prod

from brute import MOD, colours, evaluator, interpolate, inv, mul, power_sub
from polynomial import P
from trees import Side, kernel, size, tree


def weights(labels, edges):
    g = P("g")
    for bits in product((0, 1), repeat=len(labels)):
        e = sum(bits[i] * bits[j] for i, j in edges)
        yield (
            bits,
            (-1) ** e * g ** (sum(bits) - e) * prod(v for v, on in zip(labels, bits) if on),
        )


def paths():
    x, y, z, w, g, u, v = map(P, "xyzwguv")
    terms = list(weights((x, y, z, w), ((0, 1), (1, 2), (2, 3))))
    a, b, c, d = [sum(t * S[i] for S, t in terms) for i in range(4)]
    f = g * (1 + g)
    assert (a - b).sub(y=x) == x * z * (1 - w) * f
    assert (a - d).sub(w=x) == x * (z - y) * f
    assert (b - d).sub(w=y) == x * y * (z - 1) * f
    assert (b - d).sub(y=w, z=w) == w * x * (w - 1) * f
    assert (c - d).sub(y=w, z=w) == w * w * (x - 1) * f
    assert (a - c).sub(y=x, z=x) == x * w * (1 - x) * f
    assert (b - c).sub(y=x, z=x) == x * (w - x) * f
    s = sum(val * ((i - l) * u + (j - k) * v) ** 2 for (i, j, k, l), val in terms)
    assert s.sub(y=x, z=x, w=x) == 2 * g * x * (
        (1 - x + g * x + x * x) * u**2 - 2 * x * (1 + g) * u * v + (1 - x) * (1 + g * x) * v**2
    )
    for n in range(2, 8):
        E = [(0, 1), (1, 2)] + [(2, 3 + k) for k in range(n)]
        extra = [P("r" + str(k)) for k in range(n)]
        opts = list(weights([x, y, z] + extra, E))
        collapse = sum(t * (s[1] - s[0]) for s, t in opts).sub(y=x)
        assert collapse == -g * (1 + g) * x * z * prod(1 - r for r in extra)
        terms = list(weights([x, y, z, x, y] + extra[2:], E))
        uneven = sum(t * (s[1] - s[0] + s[3] - s[4]) for s, t in terms)
        assert uneven.coef("g", 1) == -z * x * (1 - 2 * y + x * y) * prod(1 - r for r in extra[2:])
    # Weighted paths up to reversal. Use just the weight multiset and a single-g coefficient.
    seen = set()
    for a, b, c, d in product(range(1, 16), repeat=4):
        if (a, b, c, d) > (d, c, b, a):
            continue
        q = Counter((a + b, c + d, a + d))
        q.subtract([a, d])
        key = tuple(sorted((a, b, c, d))), tuple(sorted((i, j) for i, j in q.items() if j))
        assert key not in seen
        seen.add(key)
    print("weighted paths", len(seen), "and all subset polynomials, short-side tests 2 through 7")


def subset_formula(t, X, Y, Z):
    # Valid also when a positive vertex sees several zeros.
    h, d, edges = kernel(t)
    zeros = [i for i, a in enumerate(h) if not a]
    g = (1 + X) * (Y - Z) * inv(Z - 1) % MOD
    total = 0
    weights = [0] * len(h)
    for bits in product((0, 1), repeat=len(zeros)):
        S = {i for i, b in zip(zeros, bits) if b}
        q = Counter()
        e = 0
        for i, j in edges:
            if i in S:
                q[j] += 1
                e += j in S
            if j in S:
                q[i] += 1
        w = (
            pow(g, len(S) - e, MOD)
            * pow(-1 - X * inv(Y), e, MOD)
            * pow(Y, sum(d[i] for i in S), MOD)
        )
        w *= mul(
            1 + X * pow(Y, d[i] - q[i], MOD) * pow(Z, h[i], MOD)
            for i in range(len(h))
            if i not in S
        )
        total += w
        for i in S:
            weights[i] += w
    return total % MOD, [u % MOD for u in weights]


def transverse(u, v, X, Y, Z, raw=False):
    a, b = tree(*u), tree(*v)
    assert size(a) == size(b)
    h, d, edges = kernel(a)
    n = size(a)

    def f(t, V):
        if not raw:
            return colours(t, X, V, Y, Z)
        p, factor = power_sub(X, V, Y, Z, n)
        return evaluator(p)(t) * inv(factor(len(h), sum(h))) % MOD

    seq = [(f(a, X + e) - f(b, X + e)) % MOD for e in range(2, len(h) + 3)]
    return interpolate(seq, 2)


def signed_shares():
    n = 0
    for (a, b), (Z, Y, X) in product(
        [
            (((1,),), ((2,),)),
            (((1, 2),), ((1, 1),)),
            (((1, 2),), ((1,), (2,))),
            (((1, 2), (1,)), ((2,), (1, 2))),
            ((), ((2,), (3,))),
            ((), ()),
        ],
        [(3, 5, 7), (7, 11, 3)],
    ):
        r, h = 2, 3
        u = (Side(a, ((h, (1, 2)),)), Side(b, ((h, (2, 2)),)))
        v = (Side(a, ((h, (2, 2)),)), Side(b, ((h, (1, 2)),)))
        t = tree(*u)
        c = transverse(u, v, X, Y, Z, True)
        assert not c[0]
        h0, _, es = kernel(t)
        centre = max(j for i, j in es if i == 0)
        W, D = subset_formula(t, X, Y, Z)
        assert W == colours(t, X, X, Y, Z)
        share = D[0] - D[centre]

        def q(p):
            a = X * pow(Y, p, MOD) * pow(Z, h, MOD)
            return a * inv(1 + a) % MOD

        diff = Z * inv(1 + X * Z) - Z**2 * inv(1 + X * Z**2)
        assert c[1] == share * (q(r - 1) - q(r)) * diff % MOD
        assert not transverse(u, v, -1, Y, Z)[1]
        assert bool(c[1]) == bool(a or b)
        n += 1
    print("signed shares:", n, "raw derivatives, including vanishing specialization")


def split_at_27_and_182():
    # New concrete examples. A fixed low jet is identical, while full U
    # differs. These are not CSF collisions.
    A, B = ((1,),), ((2,),)
    u = (Side(A, ((1, (1,)), (3, ()))), Side(B, ((1, (2,)), (4, ()))))
    v = (Side(A, ((1, (2,)), (3, ()))), Side(B, ((1, (1,)), (4, ()))))
    assert size(tree(*u)) == size(tree(*v)) == 27
    assert transverse(u, v, -1, 5, 3, True)[:3] == [0, 0, 804659312]
    assert transverse(u, v, 7, 5, 3, True)[:2] == [0, 432200199]

    def arms(counts):
        return tuple((1, (2,) * i + (1,) * (4 - i)) for i in counts)

    L, R = arms((0, 3, 3)), arms((1, 1, 4))
    A = ((1, 1),) + ((1,) * 6,) * 3
    B = ((1,) * 3,) * 3

    def case(a, b):
        return Side(A, a + ((21, ()),)), Side(B, b + ((20, ()),))

    u, v = case(L, R), case(R, L)
    assert size(tree(*u)) == size(tree(*v)) == 182
    c = transverse(u, v, 7, 5, 3, True)
    assert c[:4] == [0, 0, 0, 511934325]
    print("orders 27 and 182: equal restricted data, distinguished by transverse derivatives")


def isolated_exceptions():
    count = 0
    for d, p, e, t in product(range(1, 11), repeat=4):
        # Compare integer coefficient lists, not evaluations.
        a = Counter((d + e - 1, d + p, t, e + p))
        a.subtract((d, d + p + e - 1, t + e, p))
        ok = not any(a.values())
        assert ok == ((e == 1 and t == p) or (e > 1 and t == d == 1 and p == e)), (d, p, e, t)
        count += 1
    print("isolated-leaf pole equation:", count, "integer identities")


def run():
    paths()
    signed_shares()
    split_at_27_and_182()
    isolated_exceptions()


if __name__ == "__main__":
    run()
