"""Finite checks for Sections 7 to 9. Run with Python 3, no dependencies."""
from math import comb, factorial, prod
from fractions import Fraction as Q
from itertools import product


if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def basis(rows, p):
    """Echelon basis in input coordinate order."""
    b = {}
    for row in rows:
        v = [x % p for x in row]
        for j in range(len(v)):
            val = v[j]
            if not val:
                continue
            if j not in b:
                u = pow(val, -1, p)
                b[j] = [x * u % p for x in v]
                break
            v = [(x - val * y) % p for x, y in zip(v, b[j])]
    return b


def tensors(ebox, n):
    return [[prod(x**i for x, i in zip(xs, a)) for xs in product(range(n), repeat=len(ebox))]
            for a in product(*map(range, ebox))]


def parity_check():
    count = 0
    for n, d in [(n, 1) for n in range(2, 10)] + [(n, 2) for n in range(2, 7)] + [(3, 3)]:
        for box in product(range(1, n + 1), repeat=d):
            u = tensors(box, n)
            for r in range(n + 1):
                sign = [(-1)**sum(x < r for x in xs) for xs in product(range(n), repeat=d)]
                su = [[x * s for x, s in zip(row, sign)] for row in u]
                dim = 2 * len(u) - len(basis(u + su, 101))
                h = [max(e - r, 0) + max(e + r - n, 0) for e in box]
                assert dim == prod(h)
                if n <= 4*r <= 3*n:
                    assert n**d * dim <= prod(box)**2
                count += 1
    print("Tensor intersection dimensions and central-row bounds:", count, "passed")


def layer(k, j):
    if k == 1:
        yield (j,)
    else:
        for a in range(j + 1):
            for rest in layer(k - 1, j - a):
                yield (a,) + rest


def pivot_check():
    # Independently compute filtered kernel dimensions and the greedy pivots
    # of the full kernel on small grids with T specialized in F_p.
    p = 101
    total = nonzero = 0
    for k, e, m in [(1, 2, 9), (2, 2, 11), (2, 3, 10), (3, 2, 8), (3, 3, 7)]:
        s = p - (p-1)//2 + e - 1
        for n, T in product([2, 3, 4], [1, 9, 21]):
            grid = list(product([pow(T+b, -1, p) for b in range(n)], repeat=k))
            # Columns of the monomial coefficient matrix in decreasing degree.
            exps = [a for j in reversed(range(m)) for a in layer(k, j)]
            deg = list(map(sum, exps))
            mon = [[prod(pow(x, t, p) for x, t in zip(xs, a)) % p for xs in grid] for a in exps]
            normalized = []
            for j in range(m):
                for f in product(range(e), repeat=k):
                    normalized.append([prod(comb(s, t) * t**i for t, i in zip(a, f)) % p
                                       if sum(a) == j else 0 for a in exps])
            polys = list(basis(normalized, p).values())
            values = [[sum(x*y for x, y in zip(poly, col)) % p for col in zip(*mon)] for poly in polys]
            # Eliminate evaluated values first. Residual independent rows form
            # a kernel basis with monomial pivots ordered high-to-low.
            joint = basis([v + a for v, a in zip(values, polys)], p)
            pivot_deg = [deg[i-len(grid)] for i in joint if i >= len(grid)]
            mu = []
            for j in range(1, m+1):
                selected = [v for v, a in zip(values, polys) if max(h for x, h in zip(a,deg) if x) < j]
                mu.append(len(selected) - len(basis(selected, p)))
                assert mu[-1] == sum(h < j for h in pivot_deg)
                assert len(selected) <= k*j*e**(k-1)
                if j <= n:
                    assert mu[-1] == 0
            assert sum(mu) == sum(m-h for h in pivot_deg)
            total += 1
            nonzero += int(mu[-1] > 0)
    print("Normalized grid filtrations:", total, "passed,", nonzero, "with nonzero kernels")


def early_slices():
    # Measure the full layer rank and the rank of its restrictions to early
    # slices independently by evaluating on points of the integer simplex.
    count = 0
    for k, e in [(2, e) for e in range(2, 9)] + [(3, e) for e in range(2, 6)] + [(4, 3), (4, 2)]:
        b = 2*e-2
        for q in [(k-1)*b+1, (k-1)*b+3]:
            points = list(layer(k, q))
            vals = [[prod(x**i for x, i in zip(a, exp)) % 101 for a in points]
                    for exp in product(range(e), repeat=k)]
            dim = len(basis(vals, 101))
            assert dim == e**k - (e-1)**k
            for A0 in range(e,b+1):
                partial = [[x for x, a in zip(row, points) if a[0] <= A0] for row in vals]
                assert dim - len(basis(partial, 101)) == (b-A0)**(k-1)
                count += 1
    print("Early-slice dimension checks:", count, "passed")


def schedule_check():
    K, Hp, H = map(Q, ["4.01", "1.39", "1.395"])
    eps, xi, c, C = map(Q, [".001", ".2", "2.56", "2.565"])
    assert 4 < K < sum(Hp**i/factorial(i) for i in range(13)) and Hp < H
    assert 0 < xi < c < C and c**3-xi**3 > 12*H and (4+3*eps)**2 < 4*K
    assert C**3 * Q(".02") < Q(".70")**3
    assert C**3 / 3 < (3*Q(".595"))**3
    print("Rational schedule conditions for both displayed constants passed")


if __name__ == "__main__":
    schedule_check()
    early_slices()
    pivot_check()
    parity_check()
