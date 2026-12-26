"""Independent integer examples for the finite Section 8 iteration.

The inputs are numerical size conditions. No primality assumption or
finite field computation is involved. Run with python3 check-adaptive.py.
"""
from fractions import Fraction


def ceil_div(a, b):
    return (a + b - 1) // b


def example(height, unequal):
    H = height
    d = 4 * H**2 + 1
    loss = 4 * 131072**H
    K = 256 * d**2 * loss
    q = 2 ** (16 * H)
    F = 2048 * K * d * 2 ** (32 * H)
    assert 2*d*F <= 2 ** (57*H + 26)
    assert (128*K)**2 < 2 ** (57*H + 26)
    if unequal:
        expense = 128 * d**3 * F
        assert expense <= 2 ** (61*H + 34)
        ratio = 2 ** (48 * H**3)
        m = expense * ratio + 31
        n = 3*F - 1
        t = m*n*ratio - 11
        e = n // F
        J = ceil_div(8*d*t, m)
        assert m*n <= t and expense*t <= m*m*n
        assert 8*d*t <= m*J <= 9*d*t
        assert 4*d**2*J <= m*e
    else:
        y = 2 ** (64 * H**3)
        m = n = F*y
        e, J, t = y, y*y, y**3 // 2
        assert y > 128*K
        assert 4*K*J < t <= y**3
    p = 2*t + 1
    E, R = 2*d*e, 2*J + d*(2*d*e)
    assert 2*(d*t*e + 2*d*e*J + d*d*J*J) <= m*e*J
    assert max(8*E, d*E) <= J
    assert 4*K*J < t
    # After the first descent, compare the largest possible next cutoff
    # at each step. The Lean proof treats all smaller cutoffs as well.
    steps = 0
    maximum = Fraction(0)
    for k in range(d, 0, -1):
        s = p - t + E - 1
        assert H <= E and K >= 256*k*k*loss
        assert 128*K*E*(8*q)*(H+2)**(k-1) <= n*H**(k-1)
        assert 0 < R <= n*q**(k-1)
        assert R < s and s+R < p and K*R+2*E < p
        if R <= n:
            break
        assert k >= 2
        u = n // (128*K*E)
        P = K*R
        M = ceil_div(R, u)
        L = N = M // 4
        A = 2*E - 2
        assert 8*q <= u <= n
        assert (A+1)*(P+A) < (n-A)*(N-A)
        assert L+2*N+(k-1)*A <= M < R and L > 0
        # Divide both sides by E^(k-2) before calculating the cost.
        cost = k*k*R*R*E + ceil_div(R, L)*(
            (k-1)**2*M*M + Fraction(n*M*(M+1), 2*32768*loss)
        )
        budget = Fraction((P+1)*R*E, loss)
        assert cost < budget
        maximum = max(maximum, cost/budget)
        steps += 1
        if M <= n:
            break
        h = ceil_div(E, H)
        next_R = 2*M + (k-2)*h
        assert h <= E <= H*h and H*(E+h) <= (H+2)*E
        assert next_R <= 4*M and next_R+2*h <= R
        E, R = E+h, next_R
    assert steps <= d-1
    return steps, maximum


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    for unequal in (False, True):
        rows = [example(H, unequal) for H in range(1, 7)]
        assert all(value < Fraction(1, 50) for _, value in rows)
        label = "Unequal" if unequal else "Balanced"
        print(label, "descent counts for H = 1 to 6", [a for a, _ in rows])
    print("Every tested cost was below 1/50 of its budget")
