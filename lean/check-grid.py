"""Independent finite-field example for (15). Run with Python 3.8 or later."""

from itertools import product
from math import comb

p, t, e, E, d, J = 97, 4, 1, 4, 2, 32
R = 2 * J + d * E
s = p - t + E - 1
grid = list(product([0, 1], repeat=2))


def det(matrix):
    (a, b, c), (d, e, f), (g, h, i) = matrix
    return (a * (e*i - h*f) - b * (d*i - g*f) + c * (d*h - e*g)) % p


def row(u, v):
    """Weights 0 through 2 multiplied by (uv)^(t+2)."""
    return [(u*v)**2, 4 * (u**2*v + v**2*u), 10 * (u*u + v*v) + 16*u*v]


def weight(u, v, n):
    """Weight n multiplied by (uv)^(t+J), including singular nodes."""
    return sum(comb(t+i-1, i) * comb(t+n-i-1, n-i)
               * pow(u, J-i, p) * pow(v, J-n+i, p) for i in range(n+1)) % p


def rank(rows):
    pivots = {}
    for x in rows:
        for j in range(len(x)):
            if not x[j] % p:
                continue
            if j in pivots:
                x = [(u - x[j]*v) % p for u, v in zip(x, pivots[j])]
            else:
                pivots[j] = [u * pow(x[j], -1, p) % p for u in x]
                break
    return len(pivots)


def check_agreement():
    # The three columns have degrees at most 4, 3, 2. Replacing one
    # column by (uv)^6 gives degrees at most 17+n in column n.
    # Both sides of the cleared equality have degree at most 81.
    assert 2*J + 17 == 2*(t+J) + 9 < p
    nonzero = 0
    for T in range(p):
        pairs = [(T+a, T+b) for a, b in grid]
        distinct = [pairs[j] for j in [0, 1, 3]]
        matrix = [row(*z) for z in distinct]
        rhs = [(u*v)**6 for u, v in distinct]
        g = det(matrix)
        nonzero += g != 0
        # Cramer's determinants avoid any division at specializations.
        c = [det([r[:j] + [q] + r[j+1:] for r, q in zip(matrix, rhs)])
             for j in range(3)]
        for u, v in pairs:
            lhs = sum(c[n] * weight(u, v, n) for n in range(3))
            assert (lhs - (u*v)**(t+J) * g) % p == 0
            for n in range(J):
                signed = sum((-1)**n * comb(p-t, i) * comb(p-t, n-i)
                             * pow(u, J-i, p) * pow(v, J-n+i, p) for i in range(n+1))
                assert weight(u, v, n) == signed % p
    assert nonzero == 95
    print(f"Nonzero determinant at {nonzero} of {p} specializations")


def check_rank():
    dimension = 0
    for q in range(R):
        rows = [[comb(s, x) * comb(s, q-x) * x**i * (q-x)**j % p
                 for x in range(q+1)] for i, j in product(range(E), repeat=2)]
        dimension += rank(rows)
    # Layers 0, 1, 2 contain 1, x, y, xy. At T=1 their rank is already
    # the number of rows, so the rational function matrix has full row rank.
    grid_rank = rank([[1, pow(1+a, -1, p), pow(1+b, -1, p), pow((1+a)*(1+b), -1, p)]
                      for a, b in grid])
    assert dimension == 483 and grid_rank == len(grid)
    lower = J * (E-e+1) - E**2
    stronger = (J+d+E-e+1) * (E-e+1) - E**2
    assert R*E <= 8*lower and lower <= stronger <= dimension - grid_rank
    print(f"Dimension {dimension}, rank {grid_rank}, nullity {dimension-grid_rank}")
    print(f"Original lower bound {lower}, strengthened lower bound {stronger}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    assert s == 96 and R == 72 and R <= p-t and (p-1) % t == 0
    assert 2*d*e <= E and 8*E <= J and d*E <= J
    check_agreement()
    check_rank()
