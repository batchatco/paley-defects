"""Finite checks of the local CRT argument only. Python 3, no dependencies."""
from itertools import product
from math import comb
from collections import Counter


def mul(f, g, p, J):
    return [sum(f[j]*g[i-j] for j in range(i+1)) % p for i in range(J)]


def power(x, k, p, J):
    # (x+h)^k mod h^J
    return [comb(k, i)*pow(x, k-i, p) % p if i <= k else 0 for i in range(J)]


def local(p, t, d, J):
    # U_i = a+b_i+h and z = h in the jet ring. Independently evaluate
    # cleared series by multiplying its univariate truncated factors.
    counts = Counter()
    for c in sorted({pow(x, t, p) for x in range(1, p)}):
        defects = [x for x in range(1, p) if pow(x, t, p) != c]
        for xs in product(range(p), repeat=d):
            left = right = [1]+[0]*(J-1)
            q = 1
            for x in xs:
                left = mul(left, power(x, t+J, p, J), p, J)
                factor = [0]*J
                for r in range(J):
                    w = power(x, J-r, p, J)
                    for i in range(J-r):
                        factor[i+r] += comb(t+r-1, r)*w[i]
                right = mul(right, factor, p, J)
                for b in defects:
                    q = q*(x-b) % p
            delta = [(l-pow(c, d, p)*r) % p for l, r in zip(left, right)]
            assert all(q*z % p == 0 for z in delta)
            counts["bad" if not q else "zero" if 0 in xs else "good"] += 1
            counts["needs_mask"] += int(any(delta))
    print("p,t,d,J", (p, t, d, J), dict(counts))


def rank(rows, p):
    basis = {}
    for v in rows:
        for i in range(len(v)):
            x = v[i]
            if not x:
                continue
            if i not in basis:
                basis[i] = [y*pow(x, -1, p) % p for y in v]
                break
            v = [(a-x*b) % p for a, b in zip(v, basis[i])]
    return len(basis)


def masks(p, d, e, J, r):
    # Variables are h^l U^i. Substitute U_k = (a-b)+h.
    cols = list(product(range(J), product(range(e), repeat=d)))
    def rows():
        for k, b, order, other in product(range(d), range(r), range(J),
                                           product(range(e), repeat=d-1)):
            yield [power((7-b) % p, i[k], p, J)[order-l]
                   if order >= l and i[:k]+i[k+1:] == other else 0
                   for l, i in cols]
    actual = len(cols)-rank(rows(), p)
    assert actual == J*max(e-r, 0)**d
    return actual


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for args in [(7, 2, 2, 3), (11, 5, 3, 4), (13, 4, 3, 4), (7, 3, 4, 3)]:
        local(*args)
    for d, e in [(2, 5), (3, 3), (4, 2)]:
        print("d,e,J", (d, e, 3), "nullities from r=0 through e+1",
              [masks(17, d, e, 3, r) for r in range(e+2)])
