"""Finite paths and primary translates for the small one-degree bound."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
from collections import Counter

slopes = run_path(str(Path(__file__).with_name("general-slopes.py")))
upper = slopes["upper"]

def check(n):
    q = n//2
    p = q+1
    r = p*q+1
    D = slopes["lower_bound"](n,r)
    j,u = divmod(D+1,3)
    if u == 2:
        return "ordinary"
    f = lambda z: n-r/z
    den = n**11
    z = F(n)
    for i in range(1,j-1):
        a,b = z.numerator*den,z.denominator
        z = f(upper(F((a+b-1)//b,den),r))
    if u == 0:
        assert z <= F(r,q), (n,z)
        return "first passage"
    assert u == 1
    if n == 25:
        A,B = 2,2
    elif n < 63:
        A = {35:3,43:2,45:5,53:2,55:7}[n]
        B = 4
    else:
        A,B = min(q//4+2,(r-2*q-1)//(p+q+p+2)), p//6+2
    H,H1 = A-1,B-1
    Z = max(H,H1)
    L = q-2*A
    if B<=4:
        I = W = p-2*B-1
    else:
        I,W = p-2*B-4, p-p//2-B-4
    w = min(W,I-Z)
    assert q>=12 and A>=2 and B>=2 and A<q/2 and B<p/2
    assert B in (2,4) or (p>=32 and 5<=B<=(p-10)//2)
    assert (p+q+p+2)*A <= r-2*q-1, (n,A,B)
    assert L>=H+1 and I-Z>=5 and w>=5 and L+w-1>=13, (n,A,B,L,I,W,Z,w)
    x,y = p+F(1,q-A),q+F(1,p-B)
    assert x>z and p<f(x)<F(r,q) and q<f(y)<F(r,p), (n,x,z)
    sigma = n-y
    assert f(f(F(p)))<sigma<f(F(p))
    for a in [x,y,F(p),f(F(p)),F(r,q)]:
        assert upper(a,r) == a
    k = j+u-4
    assert k >= 0
    z = sigma
    for i in range(k+1):
        a = upper(F(int(z*den)+1,den),r)
        assert z < a < r and upper(a,r) == a
        z = f(a)
    assert a*sigma<r, n
    return "short comparison"


def translates(q):
    p = q+1
    r = p*q+1
    out = set()
    for d in range(4,q):
        for e in range(1,q-3):
            for j in range(int(e>1),13):
                out.add((q*(d+1+j)+1+e)%r)
    for d in range(3):
        for e in range(4+d,q-2):
            for j in range(13):
                out.add((q*(e+j)-p*d)%r)
    for e in range(4,q-3):
        for j in range(1,12):
            out.add((q*(e+2+j)+1)%r)
    assert len(out)==r


if __name__=='__main__':
    for q in range(12,24):
        translates(q)
    c = Counter()
    for n in range(19,2000,2):
        c[check(n)] += 1
    print(dict(c))
