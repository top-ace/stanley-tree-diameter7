"""Cross-check matching classes, star components, hidden hubs, and attachment."""

from math import prod
from random import Random

from brute import (
    MOD,
    all_trees,
    evaluator,
    interpolate,
    inv,
    kernel,
    mul,
    power_sub,
    size,
    tree,
)
from layers import coeffs
from transverse import subset_formula
from trees import Side, Y, normalized_star, z


def edge_side(T, x, y):
    """Boundary enumerator split and root polynomial measured independently."""

    def rec(t):
        A = [rec(u) for u in t]
        S = x * prod(y + c for c, _ in A)
        return S, S + sum(w + (y - 1) * c for c, w in A)

    A = T[:-1]
    B = T[-1]
    s = rec(T)[1]
    F = prod(y + rec(c)[0] for c in A)
    G = prod(y + rec(c)[0] for c in B)
    outside = sum(w + (y - 1) * q for q, w in map(rec, A + B))
    assert outside + x * y * (F + G) + x * x * F * G == s
    return s


def sets(T, x, y):
    """Literal connected subsets, no use of root recurrence."""
    from brute import edges

    E = edges(T)
    total = 0
    for S in range(1, 1 << size(T)):
        count = cross = 0
        for i, j in E:
            a, b = (S >> i) & 1, (S >> j) & 1
            count += a * b
            cross += a ^ b
        if count + 1 == S.bit_count():
            total += x ** (count + 1) * y**cross
    return total


def classify():
    seen = {}
    totals = [0, 0, 0]
    small = 0
    for n, A, B in all_trees(15):
        t = tree(A, B)
        h, d, E = kernel(t)
        if n <= 11:
            assert edge_side(t, 2, 3) == sets(t, 2, 3)
            small += 1
        # All third-colour subsets. Values at three distinct pairs.
        Z = [i for i, c in enumerate(h) if not c]
        ee = [(i, j) for i, j in E if not h[i] and not h[j]]
        adj = {i: [] for i in Z}
        for i, j in ee:
            adj[i].append(j)
            adj[j].append(i)

        def canon(i, parent):
            return d[i], tuple(sorted(canon(j, i) for j in adj[i] if j != parent))

        parts = []
        done = set()
        for i in Z:
            if i not in done:
                q = [i]
                done.add(i)
                for j in q:
                    for k in adj[j]:
                        if k not in done:
                            done.add(k)
                            q.append(k)
                parts.append(min(canon(j, -1) for j in q))
        nu = 0 if not ee else 1 + int(any(not {i, j} & {k, l} for i, j in ee for k, l in ee))
        totals[nu] += 1
        vals = []
        for g, y in ((2, 3), (11, 13), (17, 19)):
            L = 0
            for S in range(1 << len(Z)):
                active = {i for k, i in enumerate(Z) if S >> k & 1}
                e = sum(i in active and j in active for i, j in ee)
                L += (-1) ** e * g ** (len(active) - e) * y ** sum(d[i] for i in active)
            vals.append(L)
        data = (
            nu,
            tuple(sorted(d[i] for i in Z)),
            tuple(
                sorted(
                    (len(a.zero) + sum(bool(c) for _, c in a.pos), a.degree())
                    for a in (A, B)
                    if len(a.zero) + sum(bool(c) for _, c in a.pos) > 1
                )
            ),
            tuple(vals),
        )
        assert seen.setdefault(data, sorted(parts)) == sorted(parts)
    print(
        "forest recognition:",
        len(seen),
        "keys on",
        totals,
        "trees,",
        small,
        "literal connected-set tests",
    )


def zero_stats():
    rng = Random(8801)
    trials = 0
    for q in range(1, 5):
        for r in range(4):
            for k in range(4):

                def row():
                    return tuple(rng.randint(1, 4) for _ in range(rng.randint(1, 3)))

                I = tuple((rng.randint(1, 3), row()) for _ in range(k % 3)) + ((1, ()),) * (k % 2)
                J = tuple((rng.randint(1, 3), row()) for _ in range(1 + (k % 2))) + ((3, ()),)
                C = Side(tuple(row() for _ in range(q)), I)
                B = Side(tuple(row() for _ in range(r)), J, 2 + k % 3)
                t = tree(C, B)
                h, d, E = kernel(t)
                y, Z = 23, 5
                a = (y - Z) * inv(Z - 1) % MOD
                f = lambda p: (1 + a * pow(y, p, MOD)) % MOD
                wc = (
                    a * pow(y, C.degree(), MOD) * mul(1 - pow(y, len(c), MOD) for c in C.zero) % MOD
                )
                H = (wc + mul(f(len(c)) for c in C.zero)) % MOD
                base = H * mul(f(len(c)) for c in B.zero) % MOD
                U = wc * inv(H) % MOD
                zsum = lambda c: sum(pow(Z, x, MOD) for x in c)
                expected = U * sum(pow(y, len(c), MOD) * pow(Z, x, MOD) for x, c in I)
                for j, c in enumerate(C.zero):
                    power = pow(y, len(c), MOD)
                    wi = a * power * mul(
                        f(len(v)) for i, v in enumerate(C.zero) if i != j
                    ) - wc * power * inv(1 - power)
                    expected += wi * inv(H) * zsum(c)
                for row0 in B.zero:
                    expected += a * pow(y, len(row0), MOD) * inv(f(len(row0))) * zsum(row0)
                R = mul(f(len(c) - 1) * inv(f(len(c))) for c in B.zero)
                expected += (
                    pow(Z, B.label, MOD)
                    * pow(y, B.degree(), MOD)
                    * ((R - 1) * inv(inv(y) - 1) + U * R)
                )

                # Compare the derivative with a colouring recurrence on the
                # zero vertices only. Normalize after taking coefficients.
                def derivative(X):
                    # power_sub at V=X may be singular at isolated X; use
                    # generic positive integer samples.
                    p, mult = power_sub(X, X, y, Z, size(t))
                    val = evaluator(p)(t) * inv(mult(len(h), sum(h))) % MOD
                    assert val == subset_formula(t, X, y, Z)[0]
                    return val

                value = interpolate([derivative(s) for s in range(1, len(h) + 2)], 1)
                assert value[0] == base
                pos_d = sum(pow(y, i, MOD) * pow(Z, j, MOD) for i, j in zip(d, h) if j)
                # At X=0 differentiate the third-colour edge and unused
                # zero-vertex factors literally.
                zn = [i for i, j in enumerate(h) if not j]
                free = 0
                for s in range(1 << len(zn)):
                    V = {v for i, v in enumerate(zn) if s >> i & 1}
                    m = sum(i in V and j in V for i, j in E)
                    factor = (-1) ** m * pow(a, len(V) - m, MOD) * pow(y, sum(d[i] for i in V), MOD)
                    extra = len(V) - m + m * inv(y)
                    for i in zn:
                        if i in V:
                            continue
                        j = sum((u in V and v == i) or (v in V and u == i) for u, v in E)
                        extra += pow(y, d[i] - j, MOD)
                    free += factor * extra
                obs = (value[1] - free - base * pos_d) * inv(base) * inv(inv(y) - 1) % MOD
                assert obs == expected % MOD
                w = 3
                g = coeffs([sum(w + z(i) for i in c) for c in C.zero])
                G = sum(g[i] * Y(i) for i in range(1, q + 1))
                fB = coeffs([sum(w + z(i) for i in c) for c in B.zero])
                from fractions import Fraction

                FB = sum(Fraction(v * Y(B.label + i), Y(B.label)) for i, v in enumerate(fB))
                assert normalized_star(C, B, w, 1)[0] == G * FB
                trials += 1
    print("one bare centre:", trials, "third-colour derivatives and highest star layers")


def run():
    classify()
    zero_stats()


if __name__ == "__main__":
    run()
