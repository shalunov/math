"""Bound the complete support of the sector polynomial for 4 <= n < 500."""
from pathlib import Path
from runpy import run_path
from fractions import Fraction
from collections import Counter

api = run_path(str(Path(__file__).with_name("general-slopes.py")))
upper = api["upper"]


def endpoint(n, down):
    p, q, r = (n+1)//2, n//2, n*n//4+1
    den = n**10
    raw = Fraction(n)
    for i in range(1,2*n+1):
        if not p <= raw <= n:
            raise ArithmeticError("raw sector")
        a, b = raw.numerator*den, raw.denominator
        if down:
            small = Fraction(a//b, den)
            x = r/upper(r/small,r)
        else:
            large = Fraction((a+b-1)//b,den)
            x = upper(large,r)
        if (down and x > raw) or (not down and x < raw):
            raise ArithmeticError("rounding direction")
        if x == p:
            return i
        if not (r <= q*x and x <= n and upper(x,r) == x):
            raise ArithmeticError("sector")
        raw = n-r/x
    raise ArithmeticError("too many steps")


if __name__ == "__main__":
    counts = Counter()
    for n in range(4,500):
        t, r = 2+n%2, n*n//4+1
        D = api["lower_bound"](n,r)
        b = D//t
        lo, hi = endpoint(n,True), endpoint(n,False)
        if not b-1 <= lo <= b < hi <= b+2 or hi-lo > 2:
            raise ArithmeticError((n,lo,hi,b))
        shift = (lo-b,hi-b)
        counts[shift] += 1
        if shift != (0,1):
            print(n,shift,D%t)
    print(dict(counts))
