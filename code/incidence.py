"""Peeling, transverse edge markings and zero components on actual trees."""

from itertools import product
from math import factorial

from brute import MOD, all_trees, colours, evaluator, interpolate, inv, mul, power_sub
from layers import repeated
from shifts import mu, stir
from transverse import transverse
from trees import Side, kernel, size, tree


def forest_value(h, edges, include, evaluate):
    """Induced subforest, retaining exactly the indicated core vertices."""
    down = [[] for _ in h]
    roots = set(include)
    for i, j in edges:
        if i in include and j in include:
            down[i].append(j)
            roots.remove(j)

    def rec(i):
        return tuple(rec(j) for j in down[i])

    return mul(evaluate(rec(i)) for i in roots)


def peel_and_edges():
    weights = [0] + [i**3 + 13 * i + 11 for i in range(1, 15)]
    tree_eval = evaluator(weights)
    y, z = 13, 7
    counts = [0, 0, 0]
    for n, a, b in all_trees(14):
        t = tree(a, b)
        h, d, E = kernel(t)
        pos = {i for i, v in enumerate(h) if v}
        zero_edges = [(i, j) for i, j in E if i not in pos and j not in pos]
        if len(zero_edges) <= 1:
            values = []
            for e in range(n + 1):
                v = [0] + [
                    (weights[j] * e**j + (-1) ** (j - 1) * (1 - weights[1] * e)) % MOD
                    for j in range(1, n + 1)
                ]
                values.append(evaluator(v)(t))
            level = len(pos) + len(zero_edges)
            actual = interpolate(values)
            closed = forest_value(h, E, pos, tree_eval)
            if zero_edges:
                i, j = zero_edges[0]
                expected = forest_value(h, E, pos | {i}, tree_eval)
                expected += forest_value(h, E, pos | {j}, tree_eval) - weights[1] * closed
            else:
                expected = closed
            assert not any(actual[:level]) and actual[level] == expected % MOD
            counts[len(zero_edges)] += 1

        if not (not a.label and not b.label and a.zero and b.zero):
            continue
        # In the original U, g=0 is legal even though some colour edge
        # factors separately have poles. Interpolate on the whole curve.
        values = []
        for e in range(100, 101 + len(h)):
            X, V = -1 + e, (-1 + e * z * inv(y)) % MOD
            p, scale = power_sub(X, V, y, z, n)
            values.append(evaluator(p)(t) * inv(scale(len(h), sum(h))) % MOD)
        vals = interpolate(values, 100)
        v = [y**i * z**j % MOD for i, j in zip(d, h)]
        q = [u * inv(u - 1) % MOD for u in v]
        assert vals[0] == mul(1 - u for u in v) != 0
        rhs = -sum(q) + (1 - z * inv(y)) * sum(q[i] * q[j] for i, j in E)
        assert vals[1] == vals[0] * rhs % MOD
        counts[2] += 1
    print("peeling without / with a zero edge and derivative at g=0:", counts)


def mark_second():
    """A positive centre and an ordinary child have the same type."""
    count = 0
    for q, p, r, h in product(range(4), range(2, 5), range(1, 4), range(1, 3)):
        z, y = 5, 11
        a, b = (1,) * (p - 1), (2,) + (1,) * (p - 2)
        c, d = (2,) * p, (1,) + (2,) * (p - 1)

        def pair(B, I):
            C = Side(((1, 2),) * q, ((h, I),))
            R = Side((), ((h, (1,) * r),) + tuple((u, ()) for u in B), h)
            return C, R

        x, w = pair(a, c), pair(b, d)
        vals = transverse(x, w, -1, y, z, True)
        H, D, _ = kernel(tree(*x))
        base = mul(1 - y**i * z**j for i, j in zip(D, H))

        def theta(row):
            return [z**l * inv(1 - z**l) % MOD for l in row]

        def second(row):
            v = theta(row)
            return sum(s * t for i, s in enumerate(v) for t in v[i + 1 :])

        def share(k):
            return (1 - inv(1 - y**k * z**h)) % MOD

        delta = second(a) + second(c) - second(b) - second(d)
        extra = -share(r) * (sum(theta(a)) - sum(theta(b)))
        rhs = base * share(p) * (1 - share(p)) * (delta + extra)
        assert not any(vals[:2]) and vals[2] == rhs % MOD != 0
        count += 1
    print("repeated head type, second transverse coefficient:", count)


def diff(u, v, y, z):
    """Interpolate the diagonal colour sum before any division by positive factors."""
    A, B = tree(*u), tree(*v)
    assert size(A) == size(B)
    k = len(kernel(A)[0])
    assert len(kernel(B)[0]) == k
    vals = [(colours(A, x, x, y, z) - colours(B, x, x, y, z)) % MOD for x in range(1, k + 2)]
    return interpolate(vals, 1)


def last_power():
    count = 0
    for left, other in repeated():
        for r in (0, 1, 2):
            q, p = len(left.zero), len(left.zero[0])
            y, z = 7, 3
            a = (y - z) * inv(z - 1) % MOD

            def wing(t):
                return Side(t.zero, ((1, ()),))

            A, B = wing(left), wing(other)
            C = Side(((1, 2),) * r, ((1, (2,)),), 3)
            obs = diff((A, C), (B, C), y, z)
            f = (1 + a * pow(y, p, MOD)) % MOD
            k = pow(y, p, MOD)

            def bern(t):
                return sum(stir(q, i) * mu(i) * pow(t, i, MOD) for i in range(1, q + 1)) % MOD

            def moment(s):
                return sum(pow(sum(z**l for l in c), q, MOD) for c in s.zero)

            weight = f**q * bern(a * k * inv(f))
            weight += a * y ** A.degree() * (1 - k) ** q * bern(-k * inv(1 - k))
            weight *= pow(1 + a * y**2, r, MOD)
            rhs = weight * (inv(y) - 1) ** q * (moment(A) - moment(B)) * inv(factorial(q))
            assert not any(obs[:q]) and obs[q] == rhs % MOD != 0
            count += 1
    print("last star moment, including two isolates:", count)


def mark_star():
    count = 0
    for extra, h, l, p in product(range(4), range(1, 3), range(3, 5), range(1, 4)):
        y, z = 11, 5
        a = (y - z) * inv(z - 1) % MOD
        rest = tuple((1,) * (i + 1) for i in range(extra))

        def pair(peer, term):
            return Side((peer,) + rest), Side((), ((h, (2,) * p), (term, ())))

        for special in range(1 + int(not extra)):
            u = pair((l, l) if special else (h, h), h if special else l)
            v = pair((h, l), l if special else h)
            obs = diff(u, v, y, z)
            D = (y**p - 1) * z**h
            change = z**h - z**l if special else z**l - z**h
            bracket = mul(1 + a * y ** len(r) for r in rest) - y ** (1 + extra) * mul(
                1 - y ** len(r) for r in rest
            )
            rhs = bracket * D * change
            if special:
                rhs += (1 - y) * (z**h - z**l) ** 2
            rhs *= (inv(y) - 1) ** 2 * a * y**2
            assert not any(obs[:2]) and obs[2] == rhs % MOD != 0
            count += 1
    print("distinguished star leaf, including the two-leaf tie:", count)


def star_pole():
    count = 0
    for q, b, c, r in product(range(2, 6), range(1, 4), range(2, 5), range(1, 4)):
        if b >= c or r > b:
            continue
        x, y = 7, 11
        more = tuple((1,) * i for i in range(1, q - 1))

        def case(u, v):
            A = Side(((1,) * v,) + more)
            B = Side((), ((1, (2,)),) * r + ((1, ()),) * (u - r))
            return tree(A, B)

        T, T2 = case(b, c), case(c, b)
        h, d, _ = kernel(T)
        k = sum(h) + q
        values = []
        for e in range(101, k + 102):
            values.append(e**q * (colours(T, x, x, y, 1 + e) - colours(T2, x, x, y, 1 + e)) % MOD)
        vals = interpolate(values, 101)
        L = (y + x) * inv(1 + x) % MOD
        D = pow(y * (1 + x) * inv(1 + x * y) * inv(L), r, MOD)
        ag = (1 + x) * (y - 1)
        norm = mul(1 + x * y**i for i, j in zip(d, h) if j)
        V = pow(L, b + c + sum(map(len, more)), MOD) * D % MOD
        expected = (
            (1 + x) * (inv(D) - 1) * ((1 + x * y**b) * inv(L**b) - (1 + x * y**c) * inv(L**c))
        )
        if q == 2:

            def star(u, v):
                return (1 + x * y ** (u - 1) - (1 + x * inv(y)) * L**u * D) * (
                    1 + x * y ** (v - 1) - (1 + x * inv(y)) * L**v
                )

            expected += y * (star(b, c) - star(c, b)) * inv(V)
        assert vals[0] == 0 and vals[1] == expected * ag ** (q - 1) * norm * V % MOD
        count += 1
    print("pole comparison at Z=1 for a moved zero centre:", count)


def run():
    peel_and_edges()
    mark_second()
    last_power()
    mark_star()
    star_pole()


if __name__ == "__main__":
    run()
