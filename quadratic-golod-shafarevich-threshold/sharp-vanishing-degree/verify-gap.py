"""Verify the finite part of the proof in uniform-gap.md using only integers.

Run python3 verify-gap.py (or select a subrange with two arguments).
"""
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path
from runpy import run_path
from sys import argv

slope = run_path(str(Path(__file__).with_name('general-slopes.py')))
upper = slope['upper']


def rational_certificate(n, r):
    """Keep numerator gcd 1 or r. Bound denominators by additional upward rounding."""
    den = n**12
    seq = []
    raw = F(n)
    while raw > 0:
        y = upper(raw, r)
        if y.denominator > den or gcd(y.numerator, r) not in (1, r):
            a = (raw.numerator*den + raw.denominator-1)//raw.denominator
            a += (1-a) % r
            y = upper(F(a, den), r)
        seq.append(y)
        if len(seq) > 4*n:
            raise ArithmeticError(n)
        raw = n - r/y
    bound = slope['check'](n, r, seq)
    lower = slope['lower_bound'](n, r)
    if not lower <= bound <= lower + 2 + n%2:
        raise ArithmeticError((n, bound, lower))
    return bound - lower


def primes_upto(k):
    flags = bytearray([1])*(k+1)
    for i in range(2, isqrt(k)+1):
        if flags[i]:
            flags[i*i::i] = bytes((k-i*i)//i + 1)
    return [i for i in range(2,k+1) if flags[i]]


def divisor_count(x, primes):
    answer = 1
    for p in primes:
        if p*p > x:
            break
        if x % p == 0:
            multiple = 1
            while x % p == 0:
                x //= p
                multiple += 1
            answer *= multiple
    return answer * (1 if x == 1 else 2)


def small_loss_certificate(n, r, primes):
    m = F(n,2)
    t = 2+n%2
    cost = F(3,1)/m
    for k in range(1, 11):
        for sign in (-1,1):
            norm = 1 + sign*k*n + k*k*r
            cost += t*divisor_count(norm, primes)/(m*(k+sign*m/r))
        total = cost + (4*m+4)/(m*(k+1-m/r))
        if total < 1:
            return k
    raise ArithmeticError(n)


def main(lo, hi):
    if not 4 <= lo <= hi < 40000:
        raise ValueError("require 4 <= lo <= hi < 40000")
    if lo < 500:
        gaps = [rational_certificate(n, n*n//4+1) for n in range(lo,min(hi,499)+1)]
        print('Checked slope certificates', len(gaps), 'max gap', max(gaps), flush=True)
    if hi >= 500:
        # For k<=10, n<40000, the square roots of the norms are <200020.
        # Only 2 and primes congruent to 1 mod 4 can occur for even n.
        # Only 3 and primes congruent to 1 mod 3 can occur for odd n.
        primes = primes_upto(200020)
        eligible = ([p for p in primes if p == 2 or p%4 == 1],
                    [p for p in primes if p == 3 or p%3 == 1])
        cutoffs = [small_loss_certificate(n, n*n//4+1, eligible[n%2])
                   for n in range(max(lo,500), hi+1)]
        print('Checked small-loss inequalities', len(cutoffs), 'max cutoff', max(cutoffs))


if __name__ == "__main__":
    main(*map(int, argv[1:])) if len(argv) > 1 else main(4,39999)
