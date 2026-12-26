"""Original-tree checks of the formal shift calculus, including the first differences."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb, factorial
from random import Random

from brute import MOD, evaluator, inv, mul
from layers import coeffs
from moments import times
from shifts import mu, partitions
from trees import Side, Y, normalized_star, size, tree, z


def op_test(a, b, w, t):
    node = tree(a, b)

    def phi(f):
        return (-w * t * f[0] + sum(Y(j) * f[j] for j in range(1, len(f)))) % MOD

    def factor(h):
        return t * inv(Y(h)) % MOD if h else 1

    def wing(side):
        H = [0] * side.label + [factor(side.label)]
        for h, row in side.branches():
            F = [0] * h + [1]
            for l in row:
                d = t * inv(Y(l)) % MOD
                F = times(F, [1] + [0] * (l - 1) + [d * w, d])
            E = times([w, 1], F)
            E[0] += phi(F) * inv(t)
            H = times(H, [u * factor(h) % MOD for u in E])
        return H

    A, B = wing(a), wing(b)
    rhs = (phi(A) * phi(B) + t * phi(times([w, 1], times(A, B)))) * inv(t * t) % MOD
    W = [0] + [
        (
            -(w**j)
            + inv(t) * sum(comb(j - 1, k) * pow(w, j - 1 - k, MOD) * Y(k) for k in range(1, j))
        )
        % MOD
        for j in range(1, size(node) + 1)
    ]
    lhs = (
        evaluator(W)(node) * mul(factor(h) for h in a.positive_labels() + b.positive_labels()) % MOD
    )
    assert lhs == rhs, (a, b)


def marked(h, L, shift, w):
    """Direct marked set partition. shift=0 inserts E^0, not an extra position value."""
    n = len(L)
    out = 0
    for part in partitions(n + 1):
        term = Q(mu(len(part)), Y(h) ** len(part))
        for D in part:
            a = h + sum(L[i] for i in D if i != n) + int(n in D) * shift
            r = len(D) - int(n in D)
            term *= sum(comb(r, k) * w ** (r - k) * Y(a + k) for k in range(r + 1))
        out += term
    return out / mul_int(Y(l) for l in L)


def mul_int(xs):
    p = 1
    for x in xs:
        p *= x
    return p


def first(a, b, j):
    """Moment tensor difference, divided by multiplicity factorials."""
    from collections import Counter

    letters = sorted(set(i for _, r in a + b for i in r))

    def moment(U, L, h):
        return sum(mul_int(row.count(i) for i in L) for k, row in U if k == h)

    f = {}
    for d in range(j + 1):
        for L in combinations_with_replacement(letters, d):
            for h in sorted(set(k for k, _ in a + b)):
                m = moment(a, L, h) - moment(b, L, h)
                if m:
                    assert d == j
                    f[h, L] = Q(m, mul_int(factorial(r) for r in Counter(L).values()))
    assert f
    return f


def make(r):
    # A pair of positive-arm families whose moment tensors first differ at r.
    if r == 0:
        return ((1, (1,)),), ((2, (1,)),)
    if r == 1:
        return ((3, (1,)),), ((3, (2,)),)
    vals = {2: ((0, 2), (1, 1)), 3: ((0, 3, 3), (1, 1, 4))}[r]
    return tuple(
        tuple((2, (1,) * v + (2,) * (max(max(s) for s in vals) - v)) for v in q) for q in vals
    )


def first_identity(A, B, j, w):
    a, b = make(j)
    tensor = first(a, b, j)

    def V(f):
        return sum(
            x * m * marked(h, L, d, w) for (h, L), x in tensor.items() for d, m in enumerate(f) if m
        )

    def H(q):
        return coeffs([len(t) * w + sum(z(i) for i in t) for t in q])

    def psi(f):
        return sum(Y(d) * m for d, m in enumerate(f) if d)

    def E(f):
        return [w * u + v for u, v in zip(f + [0], [0] + f)]

    left, right = Side(A, a), Side(B, b)
    other, opposite = Side(A, b), Side(B, a)
    U = normalized_star(left, right, w)
    R = normalized_star(other, opposite, w)
    assert U[: j + 1] == R[: j + 1]
    F, G = H(A), H(B)
    rhs = psi(G) * V(E(F)) - psi(F) * V(E(G))
    assert U[j + 1] - R[j + 1] == rhs
    return rhs


def leading_marked(tensor, d):
    total = 0
    for (h, L), x in tensor.items():
        labels = L + (d,)
        for p in partitions(len(labels)):
            total += (
                x
                * mu(len(p))
                * Q(
                    mul_int(Y(h + sum(labels[i] for i in t)) for t in p),
                    Y(h) ** len(p) * mul_int(Y(l) for l in L),
                )
            )
    return total


def joint(A, B, k):
    def moments(q, r, d):
        return sum(Q(1, len(t) ** r) * sum(z(i) for i in t) ** (r - d) for t in q)

    f = {}
    for r in range(1, k + 1):
        for d in range(1, r + 1):
            value = moments(A, r, d) - moments(B, r, d)
            if value:
                assert r == k
                f[d] = value * Q((-1) ** (k - 1) * comb(k, d), k)
    assert f
    return f


def same_reciprocal():
    cases = [
        (((1, 2), (1, 2)), ((1, 1), (2, 2)), 3),
        (((1, 1),) + ((2,) * 6,) * 3, ((1, 1, 2),) * 3, 2),
        (((1, 1),) + ((1,) * 6,) * 3, ((1,) * 3,) * 3, 3),
        (((1,), (1, 2)), ((2,), (1, 1)), 2),
    ]
    count = 0
    for A, B, k in cases:
        s = sum(Q(1, len(r)) for r in A)
        assert s == sum(Q(1, len(r)) for r in B)
        f = joint(A, B, k)
        for j in (0, 1, 2, 3):
            tensor = first(*make(j), j)
            R1 = leading_marked(tensor, 1)
            r = sum(
                value * (leading_marked(tensor, d) - (1 + 1 / s) * Q(Y(d), Y(1)) * R1)
                for d, value in f.items()
            )
            predicted = mul_int(map(len, A + B)) * s * Y(1) * r
            deg = len(A) + len(B) + j - k
            # Finite differences recover the coefficient on the raw trees.
            vals = [first_identity(A, B, j, w) for w in range(deg + 3)]
            for _ in range(deg):
                vals = [x - y for y, x in zip(vals, vals[1:])]
            assert len(set(vals)) == 1 and vals[0] == factorial(deg) * predicted
            assert predicted
            count += 1
    print("equal reciprocal sums:", count, "true-tree pairs with leading shifts, j=0 through 3")


def star_switches():
    """Order-j side switches with fixed total collection and one positive centre."""
    count = 0
    for j in (2, 3):
        a, b = make(j)
        tensor = first(a, b, j)
        for w in (2, 5):

            def H(rows):
                return coeffs([len(r) * w + sum(z(i) for i in r) for r in rows])

            def close(F):
                return sum(Y(i) * x for i, x in enumerate(F) if i)

            def marked_side(F):
                P = [u * w + v for u, v in zip(F + [0], [0] + F)]
                return sum(
                    x * t * marked(h, L, d, w)
                    for (h, L), x in tensor.items()
                    for d, t in enumerate(P)
                    if t
                )

            for q in range(4):
                A = ((2, 1), (3,), (2, 2))[:q]
                HA = H(A)
                for r in range(3):
                    B = ((2,), (2, 3))[:r]
                    for h in (1, 2, 4):
                        HB = [0] * h + [Q(x, Y(h)) for x in H(B)]
                        u, v = Side(A, a), Side(B, b, h)
                        s, t = Side(A, b), Side(B, a, h)
                        U, R = (
                            normalized_star(u, v, w, int(q > 0)),
                            normalized_star(s, t, w, int(q > 0)),
                        )
                        k = j + int(q > 0)
                        assert U[:k] == R[:k]
                        assert U[k] - R[k] == close(HB) * marked_side(HA) - close(HA) * marked_side(
                            HB
                        )
                        count += 1
                if q:
                    U = normalized_star(Side(A, a), Side((), b), w, 1)
                    R = normalized_star(Side(A, b), Side((), a), w, 1)
                    assert U[:j] == R[:j] and U[j] - R[j] == -close(HA) * marked_side([1])
                    count += 1
    print("positive and empty opposite centres:", count, "signed switches")


def next_shift():
    """Two descending w coefficients of the normalized marked side over Q."""
    from itertools import product
    from math import prod

    from polynomial import P

    checks = 0
    E, w = P("E"), P("w")
    for q in range(1, 7):
        for p in product(range(1, 4), repeat=q):
            sigma = [Q(3 * i + 2, 5 + i) for i in range(q)]
            S = prod(E + u * w + v for u, v in zip(p, sigma))
            G = sum(S.coef("E", i) * Y(i) for i in range(1, q + 1))
            e = coeffs(p)
            C, A, D = e[0], e[1], e[2] if q > 1 else 0
            lam = 1 + Q(C, A)
            W = Q(C * C, A) * sum(s / (v * v) for v, s in zip(p, sigma)) - lam * D * z(1)
            V = (E + w) * (S - lam * G * E / Y(1))
            V -= V.coef("E")
            assert V.deg("w") < q
            assert V.coef("w", q - 1) == W * E + (D - C) * E**2
            checks += 1
    print("two leading marked side coefficients:", checks, "exact polynomial comparisons")


def symmetric():
    # Two switches, one at each order. Both comparisons use the same global
    # pool. The two signed contrasts first differ at j and l.
    count = 0
    for j, l in [(1, 0), (2, 0), (1, 1), (1, 2), (2, 2), (3, 1), (2, 3)]:
        a, b = make(j)
        c, d = make(l) if l else (((1, ()),), ())
        A = ((1, 2),)
        u, v = Side(A, a + c), Side(A, b + d)
        r, s = Side(A, b + c), Side(A, a + d)
        for w in (1, 4):
            F = normalized_star(u, v, w)
            G = normalized_star(r, s, w)
            # Smallest order from the explicit product of two contrasts.
            assert F[: j + l + 2] == G[: j + l + 2]
            assert F[j + l + 2] != G[j + l + 2]
        count += 1
    print("identical zero pools:", count, "double switches, including unequal positive counts")


def run():
    rng = Random(703)

    def wing():
        def row():
            return tuple(rng.randint(1, 4) for _ in range(rng.randint(1, 3)))

        q = rng.randrange(4)
        r = rng.randint(int(not q), 3)
        a = tuple(row() for _ in range(q))
        b = tuple((rng.randint(1, 4), row()) for _ in range(r))
        b += tuple((rng.randint(1, 3), ()) for _ in range(rng.randrange(3)))
        return Side(a, b, rng.choice((0, 0, 1, 2)))

    for _ in range(144):
        op_test(wing(), wing(), rng.randint(1, 31), rng.randint(1, 71))
    print("full operator identity: 144 original trees")
    same_reciprocal()
    star_switches()
    next_shift()
    symmetric()


if __name__ == "__main__":
    run()
