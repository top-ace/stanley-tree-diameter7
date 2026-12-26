"""Variable-moment extraction and simultaneous two-form test for positive arms."""

from itertools import combinations_with_replacement as rows
from itertools import product
from math import comb
from random import Random

from brute import MOD, evaluator, interpolate, inv, mul
from trees import Side, size, tree


def times(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return [x % MOD for x in c]


def co(row, s):
    c = [1]
    for j in row:
        c = times(c, [1, s - j])
    return c


def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % MOD


def probe(pair, s, mu):
    """Perform Lambda first on each child and then on the joint product."""
    I, K = [], []
    joint = [1]
    for side in pair:
        mult, H = 1, [1]
        for _, c in side.pos:
            if not c:
                continue
            b = co(c, s)
            a = dot(b, mu)
            mult = mult * a % MOD
            a_minus_f = [a - 1] + [-u for u in b[1:]]
            H = times(H, a_minus_f)
        I.append(mult)
        K.append(dot(H, mu))
        joint = times(joint, H)
    a, b = (int(all(c for _, c in side.pos)) for side in pair)
    m, n = (len(side.zero) for side in pair)
    return (
        I[0] * I[1]
        - a * (-s) ** m * K[0] * I[1]
        - b * (-s) ** n * K[1] * I[0]
        + a * b * (-s) ** (m + n - 1) * (K[0] * K[1] - dot(joint, mu))
    ) % MOD


def true_coefficient(pair, s, mu):
    """Construct power sums directly from moments of rho. No colours or kernel DP."""
    t = tree(*pair)
    n = size(t)
    labs = sum((side.positive_labels() for side in pair), ())
    T = sum(len(c) for side in pair for _, c in side.pos)
    R = sum(len(side.zero) for side in pair)
    sigma = inv(1 + s)
    H = (1 - sigma) % MOD
    normal = (
        pow(sigma, len(labs) - T, MOD) * pow(H, sum(labs) + R + 2, MOD) * pow(-inv(s), R + 1, MOD)
    )
    # E[(1+s x)^j]. Give unused high moments arbitrary values.
    ext = mu + [i**3 + 3 for i in range(len(mu), n)]
    moments = [
        sum(comb(j, i) * pow(s, i, MOD) * ext[i] for i in range(j + 1)) % MOD for j in range(n)
    ]
    ps = [
        [comb(j, i) * pow(-sigma, j - i, MOD) * moments[i] * sigma % MOD for i in range(j + 1)]
        for j in range(n)
    ]
    vals = []
    for e in range(n):
        powers = [pow(e, i, MOD) for i in range(n)]
        p = [0] + [(H * (-1) ** j + dot(c, powers)) % MOD for j, c in enumerate(ps)]
        assert p[1] == 1
        vals.append(evaluator(p)(t))
    ans = interpolate(vals)
    assert not any(ans[:T])
    return ans[T] * inv(normal) % MOD


def inputs(pair):
    return [c for side in pair for _, c in side.pos if c]


def top(pair, s, mu):
    # Scale every independent moment by the same variable and interpolate.
    L = len(inputs(pair)) + 3
    values = [probe(pair, s, [1, 0] + [j * x % MOD for x in mu[2:]]) for j in range(L)]
    return interpolate(values)


def order_checks(pair, s, mu, rng):
    all_rows = inputs(pair)
    P = max(map(len, all_rows))
    assert P >= 3
    deg = max(i for i, x in enumerate(top(pair, s, mu)) if x)
    hist = []
    for c in rows(range(1, 4), P):
        b = co(c, s)
        # mu_P and mu_{P+1} are solved anew at every sample. Do not impose
        # V_c=0 after taking the coefficient, or one copy can be lost.
        target = all_rows.count(c)
        samples = []
        for _ in range(2):
            fixed = [1, 0] + [rng.randrange(1, MOD) for _ in mu[2:]]
            values = []
            for t in range(deg + 1):
                m = fixed[:]
                m[P] = (t - dot(b[2:-1], m[2:P])) * inv(b[-1]) % MOD
                m[P + 1] = -dot(b[1:-1], m[2 : P + 1]) * inv(b[-1]) % MOD
                assert dot(b[2:], m[2:]) == t and not dot(b[1:], m[2:])
                values.append(top(pair, s, m)[deg])
            samples.append(next((i for i, x in enumerate(interpolate(values)) if x), deg + 1))
        assert min(samples) == target, (pair, c, samples, target)
        hist.append(target)
    # Test the high-moment derivative before or after removing a known
    # top factor. Distinct rows of the same maximum size are allowed.
    above = sum(len(c) == P for c in all_rows)

    def direction(at):
        vals = []
        for u in range(deg + 1):
            m = at[:]
            m[P + 1] = u
            vals.append(top(pair, s, m)[deg])
        return interpolate(vals)

    # A coefficient of the highest active variable > P+1 is used first.
    for h in range(len(mu) - 1, P + 1, -1):
        x = mu[:]
        x[h] += 1
        if top(pair, s, x)[deg] != top(pair, s, mu)[deg]:
            return hist, "above"
    d = direction(mu)
    if not any(d[1:]):
        c = next(c for c in all_rows if len(c) == P)
        b = co(c, s)
        out = []
        for u in range(deg + 1):
            y = mu[:]
            y[P] = u
            out.append(top(pair, s, y)[deg])
        n = interpolate(out)
        assert max(i for i, x in enumerate(n) if x) >= above
        # Check divisibility with multiplicity by each known top factor.
        for c in all_rows:
            if len(c) == P:
                b = co(c, s)
                lc, ct = b[-1], dot(b[2:-1], mu[2:P])
                for j in range(len(n) - 1, 0, -1):
                    n[j] = n[j] * inv(lc) % MOD
                    n[j - 1] = (n[j - 1] - ct * n[j]) % MOD
                assert not n[0]
                n = n[1:]
        return hist, "divide"
    j = max(i for i, x in enumerate(d) if x)
    assert j == 1 or deg >= above + 2
    values = []
    for u in range(deg + 1):
        y = mu[:]
        y[P] = u
        values.append(direction(y)[j])
    out = interpolate(values)
    assert max(i for i, x in enumerate(out) if x) >= above - 1
    return hist, "differentiate"


def examples():
    for i, (ca, cb, la, lb) in enumerate(product((0, 1), (0, 1), range(4), range(3))):
        a = ((1,),) * (1 + i % 2)
        b = ((2,),) * (1 + (i // 2) % 2)
        small = ((1, (1,)),) * la
        other = ((1, (2,)),) * lb
        U = tuple((1, (1, 1, 2)) for _ in range(1 + i % 3))
        V = ((2, (1, 3)),) if i % 3 else ()
        yield Side(a, small + U + ((1, ()),) * ca), Side(b, other + V + ((2, ()),) * cb)
    # Exceptional sign, ties in the top size, absent candidates, l>P+1.
    for d in range(1, 7):
        c = (1, 2, 3, 3)
        yield (Side(((1,),), ((1, (1,)),) + ((2, c),) * d), Side(((2,),)))
    for extra in [(), ((1, (2, 2)),), ((1, (1, 2, 3)),), ((1, (1, 2, 2, 3)),)]:
        yield Side(((2,),), ((1, (2,)), (1, (1, 1, 2, 3))) + extra), Side(((1,),))
    for k in (2, 3, 4, 5, 6):
        yield (
            Side(((1,),), ((1, (1,)),) * k + ((1, (1, 2, 3)),)),
            Side(((1,),), ((2, (2,)), (1, (2, 2, 3)))),
        )
    yield (
        Side(((1,),), ((1, (1,)), (1, (1, 1, 2)))),
        Side(((2,),), ((2, ()), (1, (1, 1, 1, 2)))),
    )


def exceptional_pole():
    """Independent polynomial calculation after cancelling common factors.

    W=P'Q-PQ'. For each disjoint pair, check the coefficient at each
    denominator root in (W'Q - 2WQ') / (WQ) without taking numeric limits.
    """
    from collections import Counter
    from fractions import Fraction
    from math import prod

    def multiply(f, g):
        h = [0] * (len(f) + len(g) - 1)
        for i, u in enumerate(f):
            for j, v in enumerate(g):
                h[i + j] += u * v
        return h

    def diff(f):
        return [i * x for i, x in enumerate(f) if i]

    def sub(f, g, factor=1):
        return [a - factor * b for a, b in zip(f, g, strict=True)]

    def expand(roots):
        p = [1]
        for i in roots:
            p = multiply(p, [-i, 1])
        return p

    def order(f, u):
        # Synthetic division at X=u, padding high zero coefficients is harmless.
        n = 0
        while f:
            f = f.copy()
            for j in range(len(f) - 1, 0, -1):
                f[j - 1] += u * f[j]
            if f[0]:
                return n, f[0]
            n += 1
            f = f[1:]
        raise AssertionError("zero polynomial")

    pairs = poles = 0
    for k in range(1, 5):
        entries = {r: expand(r) for r in rows(range(1, 8), k)}
        for (a, P), (b, Q) in product(entries.items(), repeat=2):
            if not set(a).isdisjoint(b):
                continue
            W = sub(multiply(diff(P), Q), multiply(P, diff(Q)))
            numerator = sub(multiply(diff(W), Q), multiply(W, diff(Q)), 2)
            denominator = multiply(W, Q)
            for u, count in Counter(b).items():
                r, x = order(numerator, u)
                s, y = order(denominator, u)
                assert s == r + 1 == 2 * count - 1 and x == -(count + 1) * y
                poles += 1
            # A common solution must have just one pole l, with l*(k-1)=2.
            if len(set(b)) == 1 and b[0] * (k - 1) == 2:
                assert W[0] != 0
                assert sum(Fraction(1, u) for u in a) != Fraction(k, b[0])
            assert P[0] == (-1) ** k * prod(a)
            pairs += 1
    print("reduced rational functions:", pairs, "pairs,", poles, "exact pole residues")


def run():
    from collections import Counter

    rng = Random(40)
    hist, modes = Counter(), Counter()
    n = max_n = 0
    for i, pair in enumerate(examples()):
        full = inputs(pair)
        s = -137 - i
        mu = [1, 0] + [rng.randrange(1, MOD) for _ in range(sum(map(len, full)) + 4)]
        n += 1
        max_n = max(max_n, size(tree(*pair)))
        assert true_coefficient(pair, s, mu) == probe(pair, s, mu)
        assert probe(pair, 0, mu) == mul(dot(co(c, 0), mu) for c in full)
        counts, kind = order_checks(pair, s, mu, rng)
        hist.update(counts)
        modes[kind] += 1
    assert set(hist) == set(range(7)) and len(modes) == 3
    exceptional_pole()
    print(
        "moment probes",
        n,
        "largest order",
        max_n,
        "multiplicity tests",
        dict(hist),
        "descent",
        dict(modes),
    )


if __name__ == "__main__":
    run()
