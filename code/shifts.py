"""The common initial monomial, including coefficients of repeated tokens.

One enumeration is by set partitions of positions. The second collects the
chosen blocks first and never partitions the unchosen positions explicitly.
A third computation checks arbitrary rational input tables on finite supports.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement as multi
from itertools import product
from math import factorial, lcm, prod
from random import Random


@lru_cache(None)
def stir(n, k):
    if n == 0:
        return int(k == 0)
    return 0 if k < 1 or k > n else stir(n - 1, k - 1) + k * stir(n - 1, k)


def mu(q):
    return (-1) ** (q - 1) * factorial(q - 1)


@lru_cache(None)
def partitions(n):
    if not n:
        return ((),)
    ans = []
    for p in partitions(n - 1):
        ans.append(p + ((n - 1,),))
        for i in range(len(p)):
            ans.append(p[:i] + (p[i] + (n - 1,),) + p[i + 1 :])
    return tuple(ans)


def add(acc, key, value):
    x = acc.get(key, 0) + value
    if x:
        acc[key] = x
    elif key in acc:
        del acc[key]


def combine(acc, f, c):
    for m, a in f.items():
        add(acc, m, a * c)


@lru_cache(6144)
def direct(h, L, d, length):
    # Exponents of b_i = (1/Y_i), not of Y_i.
    seed = [0] * length
    for j in L:
        seed[j - 1] += 1
    if not d:
        ans = {}
        for q in range(1, len(L) + 2):
            m = seed[:]
            m[h - 1] += q
            add(ans, tuple(m), stir(len(L) + 1, q) * mu(q))
        return ans
    values = L + (d,)
    ans = {}
    for p in partitions(len(values)):
        m = seed[:]
        m[h - 1] += len(p)
        for block in p:
            index = h + sum(values[i] for i in block)
            if index <= length:
                m[index - 1] -= 1
        add(ans, tuple(m), mu(len(p)))
    return ans


@lru_cache(None)
def binom(a, r):
    if not r:
        return 1
    return binom(a, r - 1) * (a - r + 1) // r


def leading(f):
    """Confluent evaluation at b=1 in descending index order, without a cutoff."""
    lead = []
    for _ in range(len(next(iter(f)))):
        for r in range(len({m[-1] for m in f})):
            g = {}
            for m, a in f.items():
                b = binom(m[-1], r)
                if b:
                    add(g, m[:-1], a * b)
            if g:
                lead.append(r)
                f = g
                break
        else:
            raise AssertionError("singular binomial system")
    return tuple(lead), f[()]


def triangular(j, bound, shifts):
    # Column operations are the same for every shift. Distinct pivots
    # prove the assertion for every Q-linear combination on this box.
    # U uses only y_1,...,y_bound. Any nonzero term left by setting
    # higher y to zero precedes every discarded term. Once a nonzero
    # pivot is verified, no Taylor truncation assumption is needed.
    n = bound
    pivots = {}
    largest = width = 0
    for h in range(1, bound + 1):
        for L in multi(range(1, bound + 1), j):
            combo = {(h, L): 1}
            f = direct(h, L, 0, n).copy()
            while f:
                m, c = leading(f)
                if m not in pivots:
                    break
                q, old, co = pivots[m]
                mult = Q(-c, q)
                combine(f, old, mult)
                combine(combo, co, mult)
            assert f
            pivots[m] = (c, f, combo)
            largest = max(largest, sum(m))
            width = max(width, len(combo))
            denom = lcm(*(Q(t).denominator for t in combo.values()))
            ints = {p: int(v * denom) for p, v in combo.items()}
            for d in shifts:
                test = {}
                for (r, V), a in ints.items():
                    # For d >= n the marked numerator always has index > n.
                    combine(test, direct(r, V, min(d, n), n), a)
                assert leading(test) == (m, c * denom), (j, h, L, d)
    return len(pivots), largest, width


def marks_by_positions(L):
    # Keys: total number of blocks and sorted multiset of selected
    # (ordinary labels, contains star) pairs, before substituting Y_i-1.
    ans = {}
    for partition in partitions(len(L) + 1):
        q = len(partition)
        for S in range(1 << q):
            blocks = []
            for i, b in enumerate(partition):
                if (S >> i) & 1:
                    labels = tuple(sorted(L[t] for t in b if t < len(L)))
                    blocks.append((labels, int(len(L) in b)))
            add(ans, (q, tuple(sorted(blocks))), mu(q))
    return ans


def marks_by_types(L):
    # The r! for ordering cancels against the permutations of unequal
    # selected blocks. Equal blocks still contribute a denominator.
    C = Counter(L)
    labels = sorted(C)
    block_types = []
    for m in product(*(range(C[x] + 1) for x in labels)):
        row = tuple(l for l, r in zip(labels, m) for _ in range(r))
        for star in range(int(not row), 2):
            block_types.append((row, star))
    ans = {}

    def rec(B, unused, star, begin):
        r = len(B)
        prod_fall = prod(factorial(C[x]) // factorial(unused[x]) for x in labels)
        denom = prod(factorial(n) for row, _ in B for n in Counter(row).values())
        denom *= prod(factorial(n) for n in Counter(B).values())
        assert prod_fall % denom == 0
        remaining = sum(unused.values()) + star
        for q in range(max(1, r), r + remaining + 1):
            w = stir(remaining, q - r)
            if w:
                ans[q, tuple(sorted(B))] = mu(q) * w * prod_fall // denom
        for i in range(begin, len(block_types)):
            row, used = block_types[i]
            counts = Counter(row)
            if used <= star and counts <= unused:
                rec(B + [(row, used)], unused - counts, star - used, i)

    rec([], C, 1, 0)
    return ans


def product_test():
    # Explicitly multiply marked polynomials before evaluation of E.
    # Check the leading monomial rather than a possibly vanishing sample.
    rng = Random(466)

    def tokens(j):
        table = {}
        for _ in range(4):
            h = rng.randint(1, 5)
            L = tuple(sorted(rng.randint(1, 4) for _ in range(j)))
            table[h, L] = rng.choice((-2, -1, 1, 2))
        return table

    def marked(table, singles):
        ans = {}
        for (h, L), a in table.items():
            for p in partitions(len(L) + 1):
                if singles and len(p) != len(L) + 1:
                    continue
                exp = [0] * 40
                exp[h - 1] -= len(p)
                for l in L:
                    exp[l - 1] -= 1
                for b in p:
                    j = h + sum(L[i] for i in b if i < len(L))
                    if len(L) in b:
                        mark = j
                    else:
                        exp[j - 1] += 1
                add(ans, (tuple(exp), mark), mu(len(p)) * a)
        return ans

    def least(t, u, only):
        f = {}
        a, b = marked(t, only), marked(u, only)
        for (m, i), c in a.items():
            for (s, j), d in b.items():
                row = [x + y for x, y in zip(m, s)]
                row[i + j - 1] += 1
                add(f, tuple(row), c * d)
        key = min(f)
        return key, f[key]

    for i in range(80):
        a, b = tokens(i % 4), tokens((i // 4) % 4)
        assert least(a, b, False) == least(a, b, True)
    print("marked products: 80 complete Laurent expansions")


def next_coefficient():
    # Local three-shift check. The corrected statement applies the
    # singleton cancellation only to root h. A larger root may leave
    # nonzero residual terms, but at degrees <= 0 in z_h.
    nonzero = 0
    for h in range(2, 7):
        for j in range(2, 6):
            data = [
                (h, (1,) + (h,) * (j - 1), 2),
                (h, (1,) * 2 + (h + 1,) * (j - 2), 1),
                (h + 1, (1,) + (h,) * (j - 1), 3),
            ]
            # Keep a common prefix below h in each such test.
            if j > 2:
                data[1] = (h, (1, h + 1) + (h,) * (j - 2), 1)
            else:
                data[1] = (h, (1, h + 1), 1)
            Z = [Q(i * i + 3, i + 2) for i in range(60)]
            Y = [None, Q(1)]
            for i in range(1, 58):
                Y.append(Y[-1] * (Z[i] if i != h else 1))
            A, B = {}, {}
            top = 1 + max(sum(i <= h for i in L) for g, L, _ in data if g == h)
            G = H = 0
            for g, L, a in data:
                for d, out in ((1, A), (2, B)):
                    for p in partitions(j + 1):
                        numer = [g + sum(d if i == j else L[i] for i in C) for C in p]
                        k = sum(i > h for i in numer) - len(p) * int(g > h) - sum(i > h for i in L)
                        c = (
                            Q(a * mu(len(p)))
                            * prod(Y[i] for i in numer)
                            / Y[g] ** len(p)
                            / prod(Y[i] for i in L)
                        )
                        add(out, k, c)
                        if g > h:
                            assert k <= 0
                            if d == 1 and (j,) in p:
                                nonzero += int(c * (Z[g + 1] - Z[h + 1]) != 0)
                        if g == h and d == 1 and k == top:
                            assert len(p) == j + 1
                            G += c
                            H += c * sum(Z[h + i] * (Z[h + i + 1] - Z[h + 1]) for i in L)
            assert A[top] == G and B[top] == Z[h + 1] * G and top >= 2
            assert B.get(top - 1, 0) - Z[h + 1] * A.get(top - 1, 0) == -H / j
    assert nonzero
    print("local three-shift correction: 20 tables,", nonzero, "uncancelled higher-root summands")


def cutoff_check():
    """Compare two ways to restore the block numerators, one index at a time.

    In Laurent coordinates b = 1 + y, a new index N with multiplicity k
    contributes (b_N**(-k)-1)/y_N = -sum(b_N**(-i), i=1..k).
    Strip the entire ordinary factor b**L before testing independence.
    """
    checked = collisions = nonzero = repeated = 0
    for j in range(6):
        for h, d in product((1, 2, 4), (1, 3, 9)):
            shared = {}
            for L in multi(range(1, 6), j):
                stop = h + sum(L) + d
                seed = [L.count(i) for i in range(1, stop + 1)]
                # First route. Keep the full sum in Laurent variables and
                # project, subsequently, by setting high b_i equal to one.
                full = {}
                for monomial, a in direct(h, L, d, stop).items():
                    add(full, tuple(i - k for i, k in zip(monomial, seed)), a)

                def project(level):
                    result = {}
                    for monomial, a in full.items():
                        add(result, monomial[:level], a)
                    return result

                prev = project(h)
                initial = {}
                for q in range(1, j + 2):
                    add(initial, (0,) * (h - 1) + (q,), mu(q) * stir(j + 1, q))
                assert prev == initial

                # Second route. Restore all blocks of one index at once
                # before summing over partitions. Each quotient must
                # be independent of the large ordinary labels.
                quotients = {}
                for partition in partitions(j + 1):
                    values = L + (d,)
                    counts = Counter(h + sum(values[i] for i in block) for block in partition)
                    exp = [0] * stop
                    exp[h - 1] = len(partition)
                    for N in sorted(counts):
                        out = quotients.setdefault(N, {})
                        repeated += counts[N] > 1
                        for _ in range(counts[N]):
                            exp[N - 1] -= 1
                            add(out, tuple(exp[:N]), -mu(len(partition)))
                for N in range(h + 1, stop + 1):
                    curr = project(N)
                    change = curr.copy()
                    for m, a in prev.items():
                        add(change, m + (0,), -a)
                    quotient = quotients.get(N, {})
                    recovered = {}
                    for m, a in quotient.items():
                        add(recovered, m[:-1] + (m[-1] + 1,), a)
                        add(recovered, m, -a)
                    assert recovered == change, (L, N, h, d)
                    key = N, tuple(i for i in L if i < N)
                    if key in shared:
                        assert shared[key] == quotient, (L, N, h, d)
                        collisions += 1
                        nonzero += bool(quotient)
                    else:
                        shared[key] = quotient
                    checked += 1
                    prev = curr
    assert nonzero and repeated
    print("cutoffs:", checked, "layers,", collisions, "shared low lists,",
          nonzero, "nonzero repeats,", repeated, "multiple hits")


def run():
    cutoff_check()
    next_coefficient()
    groups = total = 0
    for j in range(6):
        for L in multi(range(1, 4), j):
            u = marks_by_positions(L)
            v = marks_by_types(L)
            assert u == v, (L, set(u.items()) ^ set(v.items()))
            groups += 1
            total += len(u)
    print("block selection:", groups, "input multisets,", total, "exact grouped coefficients")
    product_test()
    count = maxdegree = width = 0
    shifts = (1, 2, 3, 4, 7, 11)
    for j, b in enumerate((9, 9, 7, 6, 5, 4, 3)):
        n, t, w = triangular(j, b, shifts)
        count += n
        maxdegree = max(t, maxdegree)
        width = max(w, width)
    print(
        "common first terms:",
        count,
        "basis vectors,",
        count * len(shifts),
        "comparisons, max degree",
        maxdegree,
        "max mixture",
        width,
    )


if __name__ == "__main__":
    run()
