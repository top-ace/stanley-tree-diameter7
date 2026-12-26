"""Small exact polynomial ring over Q, with arbitrary variable names.

A key is a sorted tuple of (name, exponent) pairs. The few divisions in
the certificates below have monic univariate divisors or rational scalars.
"""

from fractions import Fraction as Q
from itertools import permutations
from math import prod


class P:
    __slots__ = ("terms",)

    def __init__(self, data=0):
        if isinstance(data, dict):
            self.terms = {m: c for m, c in data.items() if c}
        elif isinstance(data, P):
            self.terms = data.terms
        elif isinstance(data, str):
            self.terms = {((data, 1),): 1}
        else:
            assert isinstance(data, (int, Q))
            self.terms = {(): data} if data else {}

    def __repr__(self):
        return repr(self.terms)

    def __bool__(self):
        return bool(self.terms)

    def __eq__(self, other):
        return self.terms == P(other).terms

    def __add__(self, other):
        d = dict(self.terms)
        for m, c in P(other).terms.items():
            d[m] = d.get(m, 0) + c
        return P(d)

    __radd__ = __add__

    def __neg__(self):
        return P({m: -c for m, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        out = {}
        b = P(other).terms
        for n, c in self.terms.items():
            for m, e in b.items():
                a = dict(n)
                for k, r in m:
                    a[k] = a.get(k, 0) + r
                key = tuple(sorted(a.items()))
                out[key] = out.get(key, 0) + c * e
        return P(out)

    __rmul__ = __mul__

    def __truediv__(self, c):
        return self * (Q(1) / c)

    def __pow__(self, n):
        assert n >= 0
        out, b = P(1), self
        while n:
            if n & 1:
                out *= b
            n //= 2
            if n:
                b *= b
        return out

    def deg(self, x):
        return max((dict(m).get(x, 0) for m in self.terms), default=-1)

    def coef(self, x, i=0):
        return P(
            {
                tuple(t for t in m if t[0] != x): c
                for m, c in self.terms.items()
                if dict(m).get(x, 0) == i
            }
        )

    def shift(self, x, j):
        # Multiply by x^j. Negative shifts require divisibility.
        out = {}
        for m, c in self.terms.items():
            a = dict(m)
            n = a.pop(x, 0) + j
            assert n >= 0
            if n:
                a[x] = n
            out[tuple(sorted(a.items()))] = c
        return P(out)

    def sub(self, **kwargs):
        return sum(
            (c * prod(kwargs.get(x, P(x)) ** d for x, d in m) for m, c in self.terms.items()), P()
        )

    def scalar(self):
        assert not set(self.terms) - {()}
        return self.terms.get((), 0)

    def remainder(self, g, x):
        n = g.deg(x)
        assert n >= 0
        lc = g.coef(x, n).scalar()
        f = self
        while f.deg(x) >= n:
            k = f.deg(x)
            f -= g.shift(x, k - n) * (f.coef(x, k) / lc)
        return f

    def gcd(self, g, x):
        a, b = self, g
        while b:
            a, b = b, a.remainder(b, x)
        return a / a.coef(x, a.deg(x)).scalar()


def det(mat):
    n = len(mat)
    return sum(
        (-1) ** sum(t[i] > t[j] for j in range(n) for i in range(j))
        * prod(mat[i][t[i]] for i in range(n))
        for t in permutations(range(n))
    )


def resultant(f, g, x):
    m, n = f.deg(x), g.deg(x)
    mat = []
    for h, r in ((f, n), (g, m)):
        for i in range(r):
            mat.append([h.coef(x, k - i) for k in reversed(range(m + n))])
    return det(mat)


def drop(f, x="v"):
    """Discard the constant coefficient and divide by the variable."""
    return (f - f.coef(x)).shift(x, -1)
