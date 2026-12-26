"""Enumerate multiplicity profiles from the inequalities before any elimination.

A row (a,b,f,g,s) records both numbers of branches, both indicators for a
nonzero side difference, and the indicator for a nonzero sum. In particular,
opposite differences consume space even when they give no Vandermonde column.
Zero/zero differences may use any remaining space. No upper bound on sizes.
"""

from collections import Counter, defaultdict
from itertools import product
from typing import NamedTuple


class Row(NamedTuple):
    a: int
    b: int
    f: int
    g: int
    s: int


def patterns(h, m, rho):
    k = {2: 3, 3: 5, 4: 6}[h]
    L = m - h + 1
    cap = m - rho
    # First choose a set of varying rows. The union of their two costs
    # is positive, even if B has exactly h branches in a varying row.
    options = []
    for a, b in product(range(m + 1), range(cap + h + 1)):
        for f, g, s in ((1, 0, 1), (0, 1, 1), (1, 1, 1), (1, 1, 0)):
            if a < f * h or b < g * h or b - g * h > cap:
                continue
            kept = (a if f or a > h else 0) + (b if g or b > h else 0)
            if s and kept < k:
                continue
            # With one-dimensional span, projection at the first
            # non-vanishing size constrains all nonzero sums.
            early = not ((f and a == h) or (g and b == h))
            if s and not early and rho == 1:
                continue
            if not s and f * g != 1:
                continue
            options.append((Row(a, b, f, g, s), early, int(h == 2 and s and kept == 3)))

    # Unordered row multisets. Select the prefix by existence, allowing
    # the numerical sizes to be ordered in whichever way is best.
    def visit(i, rows, x, y, rankable, count, triples, prefix_large, prefix_small):
        if count >= L + rho - 1 and rankable >= L:
            if (
                any(w.f for w in rows)
                and any(w.g for w in rows)
                and sum(w.b for w in rows) + y >= m
                and not (count == L and any(min(w.a, w.b) > h for w in rows))
            ):
                if h != 2 or (
                    triples <= 2 * rho and max(0, L - prefix_large) <= min(rho + 1, prefix_small)
                ):
                    yield rows, x, y
        if x + y == 0 or count + x + y < L + rho - 1:
            return
        for j in range(i, len(options)):
            w, early, tm = options[j]
            B = w.b - h * w.g
            if w.a > x or B > y or triples + tm > 2 * rho:
                continue
            ok = w.s and early
            yield from visit(
                j,
                rows + (w,),
                x - w.a,
                y - B,
                rankable + ok,
                count + w.s,
                triples + tm,
                prefix_large + (ok and not tm),
                prefix_small + (ok and tm),
            )

    return set(visit(0, (), m, cap, 0, 0, 0, 0, 0))


def classify(h, m, rows, x, y):
    (p,) = (w for w in rows if w.f)
    others = sorted(w.b for w in rows if not w.f)
    # The following tests are applied to the output, not to the generator.
    assert sum(w.a for w in rows) + x == m
    assert y >= 0
    assert all(w.g and w.s for w in rows if not w.f)
    if h == 4 and m == 5 and p.a == 4:
        assert p.b >= 4 and max(others) >= 6
        return "two successive derivatives"
    if h >= 3 and p.a == m:
        assert len({min(i, m - i) for i in range(1, m) if i * h % m}) >= 2
        return "two different radii"
    if h == 4:
        assert (m, p.a, p.b, others, y) == (7, 6, 0, [6, 6, 6], 0)
        return "sextic square"
    assert h == 2
    if m == 5:
        assert p.a in (4, 5) and p.b == y == 0 and others == [3, 3, 4]
        return "quartic denominator"
    if m == 4:
        assert p.a in (3, 4) and not p.g
        if p.a == 3:
            assert p.b == y == 0 and others == [3, 4]
            return "cubic denominator"
        assert others in ([3, 3], [3, 4]) and p.b + y == 7 - sum(others)
        return "cancelled cubic"
    assert m == 3
    if p.s:
        assert p.a == 3 and others in ([3], [4]) and p.b + y == 4 - sum(others)
        return "quadratic denominator"
    assert p.g and p.b == 2 and others == [3, 3] and y == 0
    return "opposite differences"


def run():
    hist = defaultdict(Counter)
    normal = defaultdict(set)
    for h in (2, 3, 4):
        for m in range(h + 1, 10):
            # Counting inequalities are themselves tested over the interval.
            for rho in range(1, m + 1):
                L = m - h + 1
                possible = []
                for j in range(L + 1):
                    saving = min(L, rho + 1) if h == 2 else 0
                    if 2 * L + h * j - saving <= 2 * m - rho and 2 * (L - j) - saving <= m - rho:
                        possible.append(j)
                if not possible:
                    continue
                assert max(possible) <= 1 and m <= (5 if h == 2 else 2 * h - 1)
                for rows, x, y in patterns(h, m, rho):
                    assert rho == 1, (h, m, rho, rows)
                    hist[h][classify(h, m, rows, x, y)] += 1
                    # An alternative convention records only unremoved rows
                    # and the number of unused slots, not their locations.
                    a = tuple(
                        sorted(
                            (
                                w.a if w.f or w.a > h else 0,
                                w.b if w.g or w.b > h else 0,
                                w.f,
                                w.g,
                                w.s,
                            )
                            for w in rows
                        )
                    )
                    for spare in range(y + 1):
                        if sum(w.b for w in rows) + spare >= m:
                            normal[h].add((m, a, sum(w.b for w in rows) + spare))
    for h in hist:
        print(
            "h =",
            h,
            "profiles",
            sum(hist[h].values()),
            "normalized",
            len(normal[h]),
            dict(hist[h]),
        )
    assert [len(normal[h]) for h in (2, 3, 4)] == [11, 1, 7]
    assert set(hist[2]) == {
        "opposite differences",
        "quadratic denominator",
        "cancelled cubic",
        "cubic denominator",
        "quartic denominator",
    }
    assert set(hist[3]) == {"two different radii"}
    assert set(hist[4]) == {"two successive derivatives", "two different radii", "sextic square"}


if __name__ == "__main__":
    run()
