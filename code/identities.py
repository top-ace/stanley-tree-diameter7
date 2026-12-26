"""Symbolic eliminations for repeated zero branches. No bounded-label assumption."""

from math import factorial, prod

from polynomial import P, det, drop, resultant


def low():
    v, t, w = map(P, "vtw")

    def nd(m, h, exceptional=True):
        a = v + t if exceptional else v + 1
        return drop((v + 1) ** (m - 1 - h) * a), drop((v + 1) ** (m - 1) * a)

    n, d = nd(3, 2)
    assert n == 1 and d == v**2 + (2 + t) * v + 1 + 2 * t
    assert ((v + 1) ** 2).remainder(d, "v").coef("v", 1) == -t
    d = d.sub(t=1)
    assert ((v + w) ** 2).remainder(d, "v") == (2 * w - 3) * v + w * w - 3
    assert ((2 * v + 3) ** 4).remainder(d, "v") == 9 != 81
    n, d = nd(4, 2, False)
    assert (1 + (v + 1) ** 2) * n == d
    for m in (4, 5):
        n, d = nd(m, 2)
        r = (n**3).remainder(d, "v")
        a, b, c = (r.coef("v", i) for i in (2, 1, 0))
        disc = b**2 - 4 * a * c
        if m == 4:
            assert r == t * (t + v) * (t + 2 * v + 3)
            assert disc == t * t * (t - 3) ** 2
            assert r.sub(t=3) == 6 * (v + 3) ** 2
        else:
            assert r.coef("v", 3) == t * (2 * t - 1)
            assert disc == t * t * (4 * t**4 - 40 * t**3 + 120 * t * t - 40 * t - 7)
            assert disc.sub(t=P(1) / 2) != 0
    n, d = nd(7, 4)
    root = v**3
    for j in (2, 1, 0):
        root += (d - root**2).coef("v", 3 + j) * v**j / 2
    assert root == (
        v**3
        + (t + 6) * v**2 / 2
        + (-t * t / 4 + 3 * t + 6) * v / 2
        + 1
        + 3 * t / 2
        - 3 * t * t / 8
        + t**3 / 16
    )
    r = root**2 - d
    r -= n * r.coef("v", 2)
    assert r.deg("v") == 1
    assert r.coef("v").gcd(r.coef("v", 1), "t") == t
    g0 = r.coef("v").shift("t", -1) * 256
    g1 = r.coef("v", 1).shift("t", -1) * 32
    assert g0 == t**5 - 52 * t**4 + 256 * t**3 - 544 * t**2 + 704 * t - 512
    assert g1 == -3 * t**4 + 16 * t**3 - 36 * t**2 + 48 * t - 32
    assert all(a % 3 == 0 for a in (g1 - (t + 1) ** 3).terms.values())
    assert g0.sub(t=-1).scalar() % 3 == 1
    bz0 = -9 * t**3 - 45 * t**2 + 64 * t - 324
    bz1 = -3 * t**4 + 125 * t**3 + 736 * t**2 - 1048 * t + 4736
    assert bz0 * g0 + bz1 * g1 == 14336
    print("low orders: cubic remainders, discriminants, sextic square and gcd verified")


def two():
    x, y, z, t, l = map(P, "xyztl")
    for r in (2, 3):
        u = (
            (1 + x * t) * (1 + y * t) ** r
            + z * (1 + y * t) * (1 + x * t) ** r
            - (x * y**r + z * y * x**r) * t ** (r + 1)
        )
        b = z * (1 + y * t) ** r - (1 + x * t) ** r - (z * y**r - x**r) * t**r
        a = u * b - (z * z - 1) * (
            (1 + x * t) ** r * (1 + y * t) ** r - (x * y) ** r * t ** (2 * r)
        )
        lx, ly = 1 + x * t, 1 + y * t
        trimmed = (
            z * (lx * ly ** (2 * r) - ly * lx ** (2 * r)) + t * (y * z * z - x) * lx**r * ly**r
        )
        trimmed -= (1 + z) * (z * y**r - x**r) * t**r
        assert not (a - trimmed).remainder(t ** (r + 1), "t")
        assert a.coef("t", 1) == y * z * z + (2 * r - 1) * (y - x) * z - x
        assert resultant(a.coef("t", 1), a.coef("t", r), "z") == (
            (2 if r == 2 else -36) * x * y * (x - y) ** (2 * r)
        )

    # For l >= 4 the first three terms see only binomial polynomials.
    def trunc(a):
        return sum(prod(l - i for i in range(j)) * (a * t) ** j / factorial(j) for j in range(4))

    X, Y = trunc(x), trunc(y)
    h = ((1 + x * t) * Y + z * (1 + y * t) * X) * (z * Y - X) - (z * z - 1) * X * Y
    a, b = (h.coef("t", i) for i in (1, 3))
    assert a == y * z * z + (2 * l - 1) * (y - x) * z - x
    rem = -l * (l - 1) * (2 * l - 1) * z * (x - y) ** 3 / 6
    assert y * (b - rem) == a * b.coef("z", 2)
    print("two equal-size groups: both resultants and the symbolic l >= 4 remainder verified")


def three():
    x = list(map(P, "xyz"))
    v = P("v")
    q = prod((v + a) ** 2 for a in x)
    b = drop(q)
    h = [x[(i + 1) % 3] - x[(i + 2) % 3] for i in range(3)]
    u = [drop(prod((v + a) ** 2 for a in x if a != r)) for r in x]
    cols = [u[i] * u[j] - b * (v + 2 * x[3 - i - j]) for i in range(3) for j in range(i + 1, 3)]
    cols.append(sum(a * c * c for a, c in zip(h, u)))
    d = det([[c.coef("v", i) for c in cols] for i in (0, 1, 2, 4)])
    p, r, s = sum(x), sum(x[i - 1] * x[i] for i in range(3)), prod(x)
    tail = p**2 * r**2 - 2 * p**3 * s - 6 * p * r * s + 36 * s * s

    def functional(f):
        return 2 * s * f.coef("v", 1) - r * f.coef("v", 0) - 12 * s * s * f.coef("v", 4)

    for col, (i, j, k) in zip(cols, ((0, 1, 2), (0, 2, 1), (1, 2, 0))):
        assert col == x[k] ** 2 * (v + 2 * x[i]) * (v + 2 * x[j]) * (v + x[k]) ** 2
        assert not functional(col)
    assert functional(cols[-1]) == 4 * prod(h) * tail
    minor = det([[c.coef("v", i) for c in cols[:3]] for i in (0, 2, 4)])
    assert minor == -4 * s**3 * prod(h)
    assert d * 2 * s == functional(cols[-1]) * minor
    squares = sum((x[i] * x[i - 1] - x[i - 1] * x[i - 2]) ** 2 for i in range(3))
    assert 3 * tail == p * p * squares + (p * r - 9 * s) ** 2 + 27 * s * s
    assert d == -8 * s * s * prod(t * t for t in h) * tail
    a, b, c = map(P, "abc")
    pos = tail.sub(x=a, y=a + b, z=a + b + c)
    assert len(pos.terms) == 25 and min(pos.terms.values()) > 0
    print(
        "three equal-size groups: functional, determinant and 25 positive gap coefficients verified"
    )


def run():
    low()
    two()
    three()


if __name__ == "__main__":
    run()
