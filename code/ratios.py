"""Follow a multiple root in the two-positive-centre degeneration.

Compute the Taylor coefficient of the full core sum by interpolation.
Only the straight tangent to the root curve is used. The comparison
side factors the inferred branch rows, independently of the evaluator.
"""

from collections import Counter
from itertools import product

from boundaries import standard
from brute import MOD, colours, evaluator, interpolate, inv, mul, power_sub
from trees import Side, kernel, size, tree


def A(row, s):
    return mul(s - i for i in row)


def slope(row, s):
    # Logarithmic derivative of prod(1 + (-1+s e)(1+e)^i) / e^len(row).
    return sum((s * i - i * (i - 1) // 2) * inv(s - i) for i in row) % MOD


def head(side):
    return tuple(h for h, row in side.pos if not row)


def children(side):
    return [(h, row) for h, row in side.pos if row]


def records(side):
    C = head(side)
    return [(side.label, C, len(C) + len(children(side)))] + [
        (h, row, len(row)) for h, row in children(side)
    ]


def initial(pair, y, a, b):
    zero = pair[0].zero + pair[1].zero
    e = sum(len(row) for s in pair for _, row, _ in records(s))
    base = pow(y * b - a, len(zero), MOD) * pow(y - 1, sum(map(len, zero)), MOD)
    base *= mul(A(row, a) for s in pair for _, row, _ in records(s))
    return e, base % MOD


def v(row, t, y, a, b):
    return pow(y, t, MOD) * A(row, b) * inv(A(row, a)) % MOD


def variation(pair, y, a, b):
    e, base = initial(pair, y, a, b)
    known = residual = 0
    heads = []
    for side in pair:
        shares = []
        for h, row, t in records(side):
            w = v(row, t, y, a, b)
            base *= 1 - w
            q = -w * inv(1 - w) % MOD
            known += slope(row, a) + q * (-a + slope(row, b) - slope(row, a))
            residual += h * q
            shares.append(q)
        for row in side.zero:
            known += -a * inv(y * b - a) + sum(a - i for i in row) * inv(y - 1)
            if len(row) == 1:
                u = -inv(y - 1) + row[0] * inv(y * b - a)
                residual += u * (1 + (y - 1) * shares[0])
        residual += (a - b) * shares[0] * sum(shares[1:])
        heads.append(shares[0])
    residual += (a - b) * heads[0] * heads[1]
    series = standard(tree(*pair), a, b, y)
    assert not any(series[:e]) and series[e] == base % MOD != 0
    assert (series[e + 1] * inv(series[e]) - known - residual) % MOD == 0


def tangent(pair, unit, a, b, y, z, singular, validate):
    node = tree(*pair)
    n = size(node)
    H = kernel(node)[0]
    dy = (z + (slope(unit, a) - slope(unit, b)) * inv(len(unit))) * y % MOD
    # g is affine. A term has at most |K| colour/edge factors,
    # at most |K|-2 powers of Y, and n-|K| leaf powers.
    values = []
    # Start away from the isolated singularities of the colour coordinates.
    start = 1001
    for e in range(start, start + n + len(H) + 1):
        X, V, Y, Z = -1 + a * e, -1 + b * e, (y + e * dy) % MOD, 1 + e
        val = colours(node, X, V, Y, Z)
        if validate and e < start + 2:
            weights, factor = power_sub(X, V, Y, Z, n)
            assert evaluator(weights)(node) == val * factor(len(H), sum(H)) % MOD
        values.append(val)
    coeff = interpolate(values, start)
    level, base = initial(pair, y, a, b)
    groups, ds = [], []
    for s in pair:
        group = []
        for h, row in children(s):
            if Counter(row) == Counter(unit * (len(row) // len(unit))):
                group.append((h, len(row)))
                level += 1
            else:
                base *= 1 - v(row, len(row), y, a, b)
        groups.append(group)
        _, row, t = records(s)[0]
        ds.append(v(row, t, y, a, b))

    def f(group, u):
        return mul(u - p * z - h for h, p in group)

    assert base % MOD
    if singular:
        assert not groups[0] and ds[0] == 1
        single = [c[0] for c in pair[0].zero if len(c) == 1]
        eta = len(single) - pair[0].label - (y - 1) * sum(single) * inv(y * b - a)
        level += 1
        expected = (a + eta) * f(groups[1], a) - (b + eta) * ds[1] * f(groups[1], b)
    else:
        expected = mul(f(g, a) - d * f(g, b) for g, d in zip(groups, ds))
    assert not any(coeff[:level]) and coeff[level] == expected * base % MOD
    return coeff[level] * inv(base) % MOD, groups, ds


def run():
    modes = Counter()
    tests = full = 0
    for unit, mode, mix in product(((1,), (1, 2)), range(4), range(3)):
        a = 37
        b = 41
        while True:
            v0 = A(unit, a) * inv(A(unit, b)) % MOD
            Y = v0 if len(unit) == 1 else pow(v0, (MOD + 1) // 4, MOD)
            if pow(Y, len(unit), MOD) == v0 and (Y * b - a) % MOD and Y != 1:
                break
            b += 1
        ca = ((3, ()),) if mode in (0, 2) else ()
        cb = ((4, ()),) * (mix % 2)
        left = ((2, unit), (3, unit * 2)) if mode <= 1 else ()
        right = ((4, unit * 2), (4, unit * 2), (1, unit))
        if mix:
            right += ((2, (3,)),)
        if mix == 2 and mode <= 1:
            left += ((3, (3, 4)),)
        A0 = Side(((1,), (2, 1)), left + ca, 3)
        B0 = Side(((3,),) * (mode % 2), right + cb, 1)
        pair = (A0, B0)
        if mode != 3:
            variation(pair, 7, a, b)
            full += 1
        k = 3 + 2 * (mode <= 1)
        probes = []
        for z in range(k + 1):
            val, groups, ds = tangent(pair, unit, a, b, Y, z, mode == 3, z == 0)
            probes.append(val)
            modes[mode] += 1
        if mode != 3:
            c = interpolate(probes)
            rhs = 0
            for group, d in zip(groups, ds):
                K = (a - b * d) * inv(1 - d) % MOD
                rhs += sum((h - K) * inv(p) for h, p in group)
            assert c[k - 1] == rhs * c[k] % MOD and c[k]
            tests += 1
    print(
        "root tangents by centre pattern:",
        dict(modes),
        "first variations",
        full,
        "ratio coefficients",
        tests,
    )


if __name__ == "__main__":
    run()
