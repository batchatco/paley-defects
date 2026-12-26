"""Exact numerical inequalities in the Paley manuscript, with finite identity tests.

Run without -O. Only Python's standard library is required.
"""
from fractions import Fraction as F
from math import comb, prod
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def explicit():
    # N >= 165 eJ/n - 1 and b = 4e-2 give N-b >= 161 eJ/n.
    x, cap = F(1,500), F(159,4)
    assert (3*165+4)*x < 1
    assert (1-4*x)*161 > F(1597,10) > F(1591,10) > 4*(cap+4*x)
    assert (cap+4*x)/100 < 1
    left = (cap*(1-4*x)-8*(2+4*x)**2)/(2+169*x)
    right = (3+F(4,164))**2*165*x
    assert left > F(306,100) > F(302,100) > right
    print("Lemma 5(i), normalized left lower and right upper bounds:", left, right)
    # Theorem 1, and the limiting constant of Corollary 3.
    assert 1-F(1,2)-F(4,500)-F(120000,2000000) > F(2,5)
    assert F(2,5)/2/6000 == F(1,30000)
    assert F(1,500*4)*F(1,2)*F(1,2) == F(1,8000) > F(1,9000)
    assert F(2,9000) == F(1,4500)
    assert F(20)**5 > 2000000
    print("Theorem 1 and Corollary 3 numerical constants: PASS")


def full_field_trimming():
    """Check both squared inequalities in Corollary 3 without floating point."""
    tested = 0
    for p in (3, 5, 7, 11, 13, 17, 31, 97, 257):
        for k in range(2, p):
            if (p-1) % k:
                continue
            t = (p-1)//k
            for other in range(1, p+1):
                for m, n in ((other, p), (p, other)) if other < p else ((p, p),):
                    s2 = F(t, m*n)
                    assert s2 < 1
                    assert s2*m*m >= F(m, 2*k) and s2*n*n >= F(n, 2*k)
                    # The original estimates fail exactly at the full opposite size.
                    assert (s2*m*m < F(m, k)) == (n == p)
                    assert (s2*n*n < F(n, k)) == (m == p)
                    tested += 1
    print("Corollary 3 full-field trimming cases:", tested)


def identity():
    tested = 0
    for s in range(2,31):
        for h in range(1,s+1):
            for i,z in product(range(h+1),range(s+1)):
                def fall(x,y):
                    return prod(range(x-y+1,x+1))
                a = comb(s-h,z-i) if z>=i else 0
                assert a*fall(s,h) == comb(s,z)*fall(z,i)*fall(s-z,h-i)
                tested += 1
    print("Falling factorial identity (8), integer tests:", tested)


def recurrence():
    tested = 0
    for p, t in [(17,8),(31,10),(43,14)]:
        for d in (2,3,4):
            for U in product((1,2,5), repeat=d):
                P=[1]
                W=[1]+[0]*6
                for u in U:
                    P=[(u*a-b)%p for a,b in zip(P+[0],[0]+P)]
                    coeff=[comb(t+j-1,j)*pow(u,-t-j,p)%p for j in range(7)]
                    W=[sum(W[i]*coeff[j-i] for i in range(j+1))%p for j in range(7)]
                for j in range(1,7):
                    assert sum((j-i+t*i)*P[i]*W[j-i] for i in range(min(d,j)+1))%p==0
                    tested+=1
    print("Generator recurrence PW' + tP'W, modular tests:",tested)


if __name__=="__main__":
    explicit()
    full_field_trimming()
    identity()
    recurrence()
    print("PASS")
