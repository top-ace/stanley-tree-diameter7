"""Check both upper star layers on the original trees over Q."""

from fractions import Fraction as Q
from itertools import combinations
from itertools import combinations_with_replacement as multisets
from random import Random

from trees import Side, Y, normalized_star, size, tree, z


def coeffs(forms):
    a = [1]
    for v in forms:
        a = [x * v + y for x, y in zip(a + [0], [0] + a)]
    return a  # coefficient of s^i in product(s+form)


def layers(left, right, w):
    assert not left.label and not right.label and left.zero and right.zero

    def x(i):
        return w + z(i)

    def b(i):
        return x(i) * x(i + 1) - w * (x(i + 1) - x(i))

    def S(i):
        assert i >= 1
        return Q(Y(i), Y(1))

    def one(side):
        ls = [sum(map(x, r)) for r in side.zero]
        e = coeffs(ls)
        g = sum(e[i] * S(i) for i in range(1, len(e)))
        T = -w * e[0]
        for h, c in side.pos:
            T += sum(a * S(h + i) / S(h) * x(h + i) for i, a in enumerate(e))
        for r, row in enumerate(side.zero):
            t = coeffs(ls[:r] + ls[r + 1 :])
            for h in row:
                T += sum(a * S(h + i) / S(h) * b(h + i) for i, a in enumerate(t))
            for h, k in combinations(row, 2):
                T += sum(t[i] * S(i) for i in range(1, len(t))) * S(h + k) * b(h + k) / S(h) / S(k)
        return e, g, T

    e, g, t = one(left)
    f, h, u = one(right)
    join = sum(
        a * c * (S(i + j) * x(i + j) if i + j else 1)
        for i, a in enumerate(e)
        for j, c in enumerate(f)
    )
    correction = sum(
        S(r + l) * x(r + l) / S(r) / S(l)
        for side in (left, right)
        for r, row in side.pos
        for l in row
    )
    return Y(1) ** 2 * g * h, Y(1) * (t * h + u * g + join + g * h * correction)


def repeated():
    """Distinct rows with all lower moments equal (Prouhet-type examples)."""
    pairs = [
        ((0, 2), (1, 1)),
        ((0, 3), (1, 2)),
        ((0, 4, 5), (1, 2, 6)),
        ((0, 4, 7, 11), (1, 2, 9, 10)),
    ]
    for a, b in pairs:
        m = len(a)
        for p in (max(a + b), max(a + b) + 1):

            def wing(q):
                return Side(tuple((1,) * j + (2,) * (p - j) for j in q))

            for j in range(m):
                assert sum(x**j for x in a) == sum(x**j for x in b)
            assert sum(x**m for x in a) != sum(x**m for x in b)
            yield wing(a), wing(b)


def test_ledger():
    # Exact comparison of polar orders after the residue has been taken.
    # A pair h,k is ordered by position, with equality of labels allowed.
    checks, terms = 0, 0
    for m in range(2, 9):
        last = None
        for L in multisets(range(2, 11), m):
            output = {}
            for h, k in set(combinations(L, 2)):
                r = [L.count(i) for i in range(21)]
                r[h] -= 1
                r[k] -= 1
                for i in range(2, h + k):
                    r[i] += 1
                for lim in (h, k):
                    for i in range(2, lim):
                        r[i] -= 1
                assert sum(r) == m
                output[h, k] = tuple(r)
                terms += 1
            top = max(output.values())
            assert top == output[L[:2]] and list(output.values()).count(top) == 1
            assert last is None or last > top
            checks += 1
            last = top
    print("uniform-group residue:", checks, "monomials,", terms, "distinct derivative choices")


def row_sums():
    # A primitive test of normalization by deleting just the constant.
    counts = ties = sq = 0
    for p in range(1, 5):
        rows = []
        for shift in (0, 1):
            for row in multisets(range(1, 8), p - shift):
                N = [0] * shift + coeffs([-Q(1, l) for l in row])
                rows.append((row, tuple(N[1:])))
        seen, weak = {}, {}
        for (r, n), (s, m) in multisets(rows, 2):
            first = tuple(sorted(r + s))
            key = first, tuple(sorted((n, m)))
            assert seen.setdefault(key, (r, s)) == (r, s)
            if n == m and r != s:
                ties += 1
            if p == len(r) == len(s) == 2:
                alt = first, sum(sum(Q(1, i) for i in t) ** 2 for t in (r, s))
                assert weak.setdefault(alt, (r, s)) == (r, s)
                sq += 1
            counts += 1
    assert ties
    print("row pairs", counts, "nonidentical monic ties", ties, "size-two weak tests", sq)


def run():
    test_ledger()
    row_sums()
    rng = Random(8018)

    def make(m):
        def labels(l):
            return tuple(rng.randint(1, 4) for _ in range(l))

        return Side(
            tuple(labels(rng.randint(1, 3)) for _ in range(m)),
            tuple((rng.randint(1, 3), labels(rng.randrange(4))) for _ in range(rng.randrange(3))),
        )

    count = largest = 0
    for i in range(48):
        a, b = make(1 + i % 3), make(1 + i // 3 % 4)
        w = 2 + i % 5
        assert tuple(normalized_star(a, b, w)[:2]) == layers(a, b, w)
        count += 1
        largest = max(largest, size(tree(a, b)))
    changes = 0
    for a, b in repeated():
        c = Side(((1,), (1, 2)), ((2, (1,)),))
        top = []
        for wing in (a, b):
            r = normalized_star(wing, c, 3)[:2]
            assert tuple(r) == layers(wing, c, 3)
            top.append(r)
            largest = max(largest, size(tree(wing, c)))
        assert top[0][0] == top[1][0] and top[0][1] != top[1][1]
        changes += 1

    # A genuine equality of sums, not products, of the last coefficients.
    def half(r):
        return Side(((1,) * (7 - r) + (2,) * (7 + r), (1,) * (7 + r) + (2,) * (7 - r)))

    u, v = normalized_star(half(1), half(7), 3), normalized_star(half(5), half(5), 3)
    assert u[0] == v[0] and u[1] != v[1]
    assert tuple(u[:2]) == layers(half(1), half(7), 3)
    assert tuple(v[:2]) == layers(half(5), half(5), 3)
    largest = max(largest, size(tree(half(1), half(7))))
    print(
        "upper layers: mixed",
        count,
        "last-coefficient pairs",
        changes,
        "one product-only obstruction, largest order",
        largest,
    )


if __name__ == "__main__":
    run()
