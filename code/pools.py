"""Bounded adversarial searches over actual branch pools, including deficient columns."""

from collections import Counter, defaultdict
from itertools import combinations_with_replacement as multisets
from itertools import product
from math import lcm, prod
from random import Random

from brute import MOD
from layers import layers
from operators import op_test
from trees import Side, normalized_star, size, tree


def triples():
    # For p=2, remove N itself. Use only totals and the square of the
    # reciprocal projection. A 2nd moment matrix is a multigraph here.
    L = lcm(*range(1, 13))
    pairs = list(multisets(range(1, 13), 2))
    weight = {r: sum(L // a for a in r) for r in pairs}
    by = defaultdict(list)
    for a in multisets(pairs, 3):
        key = (tuple(sorted(sum(a, ()))), sum(weight[x] ** 2 for x in a))
        by[key].append(a)
    ties = 0
    for group in by.values():
        if len(group) == 1:
            continue
        projections = set()
        for a in group:
            z = [0] * 13
            for i, j in a:
                z[i] += weight[i, j]
                z[j] += weight[i, j]
            assert tuple(z) not in projections
            projections.add(tuple(z))
        ties += len(group) * (len(group) - 1) // 2
    assert ties == 298
    print(
        "weakened size-two data:",
        sum(map(len, by.values())),
        "triples,",
        ties,
        "ties separated by polarization",
    )


def row_moments():
    # Pairs in each bin have identical N and lower moments in all
    # directions. Repetitions are included. Discard no ambiguous N a priori.
    alphabet = range(1, 7)
    L = lcm(*alphabet)
    count = ties = 0
    for p, h, m in [(2, 2, 2), (2, 3, 4), (2, 4, 5), (2, 5, 7), (3, 3, 4)]:
        choices = list(multisets(alphabet, p))

        def code(row):
            return tuple(sum((L // a) ** j for a in row) for j in range(1, p))

        bins = Counter(map(code, choices))
        # Singleton N bins cancel outright. A repeated N on opposite
        # supports is the only possible residual part of a counterexample.
        if p == 3:
            # A seed of different triples sharing both reciprocal sums.
            lookup = {}
            for r in multisets(range(1, 101), 3):
                a, b, c = r
                K = ((a * b + b * c + c * a), a + b + c, a * b * c)
                from math import gcd

                g = gcd(*K)
                K = tuple(x // g for x in K)
                if K in lookup:
                    choices = [lookup[K], r]
                    assert all(set(choices[0]).isdisjoint(t) for t in choices[1:])
                    break
                lookup[K] = r
            assert len(choices) == 2
            L = lcm(*sum(choices, ()))
            alphabet = sorted(set(sum(choices, ())))
            assert code(choices[0]) == code(choices[1])
        else:
            choices = [r for r in choices if bins[code(r)] > 1] + [(1, 1), (1, 2), (2, 2), (3, 4)]
        # A single linear projection is a deliberately weaker test.
        # The base is chosen so that directions encode the entire row.
        vals = [sum((p + 1) ** i * r.count(a) for i, a in enumerate(alphabet)) for r in choices]
        table = {}
        for r in range(1, m + 1):
            for group in multisets(range(len(choices)), r):
                key = (
                    tuple(sorted(code(choices[i]) for i in group)),
                    tuple(sum(vals[i] ** j for i in group) for j in range(1, h)),
                )
                if key in table:
                    # Resolve any accidental collision of the weak projection
                    # by all multivariate moments.
                    for other in table[key]:

                        def moments(G):
                            return tuple(
                                sum(prod(choices[i].count(x) for x in tup) for i in G)
                                for j in range(1, h)
                                for tup in multisets(alphabet, j)
                            )

                        assert moments(group) != moments(other)
                        ties += 1
                    table[key].append(group)
                else:
                    table[key] = [group]
                count += 1
    print("low-multiplicity tests:", count, "pools,", ties, "auxiliary projection ties")


def signatures(profile, probes, restricted):
    # Entries are the numbers of labels equal to 2 on each branch. The
    # complementary labels equal 1. Each tuple represents a genuine half.
    parts = tuple(Counter(profile).items())
    choices = [tuple(multisets(range(p + 1) if not restricted else (0, p), m)) for p, m in parts]
    for word in product(*choices):
        table = tuple((p, i) for (p, _), w in zip(parts, word) for i in w)
        total = tuple(sum(w) for w in word)

        def evaluate(y):
            x, u = y[:-1], y[-1]
            # Newton differences: keep all coefficients except the last.
            row = [1]
            for p, i in table:
                L = ((p - i) * x[0] + i * x[1]) % MOD
                row = [(r + L * s) % MOD for r, s in zip(row + [0], [0] + row)]
            j = 1
            value = 0
            for k in range(len(profile)):
                value = (value + row[-2 - k] * j) % MOD
                j = j * (u + x[k]) % MOD
            return value

        yield table, total, tuple(evaluate(y) for y in probes)


def pair_search():
    rng = Random(119)
    probes = [[rng.randrange(1, MOD) for _ in range(22)] for i in range(3)]
    count = examples = order = 0
    for m, n, restricted in [
        ((1, 2, 2), (1, 2, 2), False),
        ((2, 2, 3, 3), (2, 2, 3, 3), False),
        ((2,) * 3 + (3,) * 3, (2,) * 3 + (3,) * 3, False),
        ((2, 2, 3, 3, 4, 4), (2, 2, 3, 3, 4, 4), False),
        ((1, 4, 4), (2, 2, 5), False),
        ((1, 2, 2), (2, 2) + (3,) * 3 + (4,) * 3, False),
        ((2,) * 4 + (1,), (3,) * 3 + (4,) * 3 + (5,) * 4, True),
        ((2,) * 6 + (1,), (3,) * 6 + (4,) * 6 + (5,) * 6, True),
    ]:
        same = m == n
        left = list(signatures(m, probes, restricted))
        right = left if same else list(signatures(n, probes, restricted))
        seen = set()
        groups = sorted(set(m + n))

        def aux(t):
            # Keep both side totals, N except at size two, and the
            # reciprocal square total there. Only used when M_A != M_B.
            return (
                tuple(sum(i for p, i in t if p == d) for d in groups),
                tuple((p, i) for p, i in t if p > 2),
                sum((4 - i) ** 2 for p, i in t if p == 2),
            )

        if not same:
            left = [(u, aux(u), s) for u, _, s in left]
            right = [(u, aux(u), s) for u, _, s in right]
        for i, (u, a, s) in enumerate(left):
            for v, b, t in right[i if same else 0 :]:
                key = tuple(x * y % MOD for x, y in zip(s, t))
                if same:
                    key += tuple(
                        tuple(sorted((x, y)))
                        for (p, q), x, y in zip(Counter(m).items(), a, b)
                        if q == 1
                    )
                else:
                    key += (a[0], b[0], tuple(sorted(a[1] + b[1])), a[2] + b[2])
                assert key not in seen, (m, n, u, v)
                seen.add(key)
                count += 1

        # Go back to raw edge cuts for sample representatives of each family.
        def grow(t):
            return Side(tuple((1,) * (p - i) + (2,) * i for p, i in t))

        for _ in range(2):
            A, B = grow(rng.choice(left)[0]), grow(rng.choice(right)[0])
            order = max(order, size(tree(A, B)))
            op_test(A, B, 7, 13)
            assert normalized_star(A, B, 2)[:2] == list(layers(A, B, 2))
            examples += 1
    print("joint product search:", count, "pairs,", examples, "raw checks up to order", order)


def single_cases():
    from polynomial import P, drop

    v = P("v")

    def columns(a, p):
        q = prod(v + i for i in a)
        L = list(a)
        L.remove(p)
        L.remove(p)
        return drop(q), drop(prod((v + i for i in L), start=P(1)))

    # Explicitly retain the singular matrix instead of testing only full-rank samples.
    assert columns((1, 4, 4), 4) == columns((2, 2, 5), 2) == (v * v + 9 * v + 24, P(1))
    # A genuine highest-layer collision involving an isolated zero component.
    s = (1, 1, 2, 2)
    A = ((1, 1), (2, 2))
    B = ((1, 2), (1, 2))

    def make(a, b):
        return Side(a + (s + s,)), Side(tuple(i + s for i in b), (), 1)

    aa, bb = make(A, B), make(B, A)
    assert size(tree(*aa)) == size(tree(*bb)) == 68
    for w in (1, 2, 5):
        assert normalized_star(*aa, w, 1)[0] == normalized_star(*bb, w, 1)[0]
    from brute import colours, interpolate

    def diff(i):
        return (colours(tree(*aa), i, i, 5, 3) - colours(tree(*bb), i, i, 5, 3)) % MOD

    c = interpolate([diff(i) for i in range(1, 70)], 1)
    assert c[0] == c[1] == 0 and c[2]
    print("singular column pair and 68-vertex isolating example verified")


def run():
    triples()
    row_moments()
    single_cases()
    pair_search()


if __name__ == "__main__":
    run()
