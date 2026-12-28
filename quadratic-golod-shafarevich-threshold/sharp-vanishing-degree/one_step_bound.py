"""Integer certificates for the one-step gap estimate. Python 3."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from runpy import run_path

directory = Path(__file__).resolve().parent
gaps = run_path(str(directory / 'verify-gap.py'))
slopes = gaps['slope']
upper = slopes['upper']


def cost(n, primes):
    m = F(n, 2)
    r = n*n//4+1
    t = 2+n%2
    goal = F(1, 6) if t == 3 else F(2, 5)
    total = F(0)
    for k in range(1, 55):
        for sign in (-1,1):
            d = gaps['divisor_count'](1+sign*k*n+k*k*r, primes)
            total += d / (m*(k+sign*m/r))
        if total + (4*m+4)/(t*m*(k+1-m/r)) < goal:
            return k
    raise ValueError(n)


def even(n):
    m = n//2
    r = m*m+1
    D = slopes['lower_bound'](n,r)
    if D%2 == 0:
        return 'sector'
    j = (D+1)//2
    den = n**12
    y = F(n)
    for i in range(1,j-1):
        y = n-r/upper(F((y.numerator*den+y.denominator-1)//y.denominator,den),r)
    if y <= F(r,m):
        return 'ordinary'
    A = (m-3)//3
    assert A >= 2 and y < m+F(1,m-A)
    return 'comparison'


if __name__ == '__main__':
    all_primes = gaps['primes_upto'](1080200)
    for t, start in [(2,500),(3,2001)]:
        primes = [p for p in all_primes if p==t or p%(4 if t==2 else 3)==1]
        cutoffs = [cost(n,primes) for n in range(start,40000,2)]
        print('t', t, 'count', len(cutoffs), 'largest cutoff', max(cutoffs), flush=True)
    groups = {k:[] for k in ['sector','ordinary','comparison']}
    for n in range(4,500,2):
        groups[even(n)].append(n)
    print('Small even',[(k,len(v)) for k,v in groups.items()])
    print('Comparison',groups['comparison'])
