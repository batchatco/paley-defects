"""Arithmetic in Corollary 8 and finite tests of the column decomposition."""
from fractions import Fraction as Q
from math import isqrt
from itertools import combinations
from cmath import exp, pi

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def constants():
    x = 10**7
    gamma, Jmax = Q(20001, 20000), Q(2001, 1000)
    # Normalized endpoint checks. For larger x each term in 1/x decreases.
    assert (gamma - 1) * x >= 10
    assert gamma**2 < 2*(1-Q(1, x*x))
    assert 2 + Q(1,x) <= Jmax <= Q(x*x-1,200*x)
    assert gamma + 8*Jmax < 18
    limit = gamma**2 - 1/(2000*Jmax) + Q(18,x)
    delta, equal = Q(99993,100000), Q(999931,10**6)
    assert limit < delta**2
    assert delta + 2*gamma/x < equal < 1
    assert (1+delta)/(1-delta) < 170**2
    assert (1+equal)/(1-equal) < 171**2
    print("Corollary 8 exact upper bound for squared norm:", limit)
    print("Support, threshold, rounding, Fourier perturbation and condition constants: PASS")


def arithmetic():
    count = 0
    # The integer part of gamma*sqrt(p) is computed exactly, even at endpoints.
    for x in [10**7, 10**7+1, 10**8, 10**9, 10**12]:
        for p in [x*x-3, x*x, x*x+1, x*x+2*x-1]:
            if p < 10**14 or p % 4 != 1:
                continue
            n = isqrt(20001**2*p)//20000
            t = (p-1)//2
            for m in (n-1, n):
                J = (4*t+m-1)//m
                assert (m-8)**2 >= p and m <= J <= t//100
                boundary = isqrt(500*J)
                for b in [0, 1, boundary-1, boundary, boundary+1, m//2, m-1, m]:
                    e = b*b//(500*J)
                    assert b <= J and e*J <= b*b//500
                    bound = Q((m-8)*b*b, 1000*J)-Q(m,2)-4*J
                    actual = e*(m-Q(2*t,J)-4)-4*J if e else 0
                    assert actual >= bound
                    count += 1
    print("Integer parameter cases (including nonprime test sizes):",count)


def supports():
    count = cols = 0
    for p in [5, 13, 17, 29, 37]:
        residues = {i*i % p for i in range(1,p)}
        def chi(i):
            return 0 if i%p == 0 else (1 if i%p in residues else -1)
        def entry(i,j):
            return int(i!=j) if p in (i,j) else chi(i-j)
        V = range(p+1)
        assert all(sum(entry(i,h)*entry(h,j) for h in V) == p*(i==j)
                   for i in V for j in V)
        # Numerical Fourier normalization checks only. No spectral bound
        # is inferred from these small primes.
        for a in range(1,p):
            z = sum(exp(2j*pi*((a*r)%p)/p) for r in residues)
            assert abs((1+2*z)/p-chi(a)/p**0.5) < 1e-11
            assert abs(2*(1+z)/(p+1)-(1+chi(a)*p**0.5)/(p+1)) < 1e-11
        for size in ([1,2,3,4,5,6] if p==5 else [3,4]):
            for T in combinations(V,size):
                if p>17 and T[0]!=0: continue
                A = [i for i in T if i!=p]
                count += 1
                for k in T:
                    pos = [j for j in A if entry(j,k)==1]
                    neg = [j for j in A if entry(j,k)==-1]
                    assert len(pos)+len(neg) >= len(A)-1
                    assert 2*(len(pos)**2+len(neg)**2) >= max(0,len(A)-1)**2
                    val = sum(abs(sum(entry(i,j)*entry(j,k) for j in T)) for i in T)
                    gap = sum(len(U)-abs(sum(chi(i-j) for j in U))
                              for U in (pos,neg) for i in A)
                    assert val <= size**2 - gap
                    cols += 1
    print("Conference identity and Fourier normalizations: PASS")
    print("Support cases:",count,"squared-matrix columns:",cols)


if __name__ == '__main__':
    constants()
    arithmetic()
    supports()
