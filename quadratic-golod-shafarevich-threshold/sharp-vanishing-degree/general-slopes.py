"""Exact certificates for general-pairs.md. Run with a single n or an inclusive range.

Examples
    python3 general-slopes.py 10
    python3 general-slopes.py 4 100

The default arithmetic uses Python integers. The Stern-Brocot interval walk
skips consecutive mediants on one side by solving a linear congruence.
Use --slow for the elementary single-mediant check.
"""
from fractions import Fraction
from math import gcd
import argparse


def lower_bound(n, r):
    a, b, j = 1, n, 1
    while b > 0:
        a, b, j = b, n*b - r*a, j+1
    return j


def first_hit(p, u, r, count):
    """First i in 1..count with r dividing p+i*u, if any.

    The Farey condition gives gcd(p,u)=1. The congruence is therefore
    soluble exactly when u is a unit modulo r.
    """
    if gcd(u, r) != 1:
        return None
    i = (-p*pow(u, -1, r)) % r or r
    return i if i <= count else None


def upper(x, r, slow=False):
    """Least admissible number at least x, with 1 as a lower cutoff."""
    if x <= 1:
        return Fraction(1)
    a, b = x.numerator, x.denominator
    if b == 1:
        return x
    p, q, u, v = a//b, 1, a//b + 1, 1
    # Exact positive distances multiplied by b*q or b*v.
    left, right = a - p*b, u*b - a
    while True:
        if p % r == 0 or u % r == 0:
            return Fraction(u, v)
        if left == right:
            return x
        if left > right:
            steps = 1 if slow else (left-1)//right
            if not slow and first_hit(p, u, r, steps) is not None:
                return Fraction(u, v)
            p, q = p+steps*u, q+steps*v
            left -= steps*right
        else:
            steps = 1 if slow else (right-1)//left
            hit = None if slow else first_hit(u, p, r, steps)
            if hit is not None:
                return Fraction(u+hit*p, v+hit*q)
            u, v = u+steps*p, v+steps*q
            right -= steps*left


def construct(n, r, slow=False):
    sequence = []
    x = Fraction(n)
    while x > 0:
        y = upper(x, r, slow)
        if sequence and y >= sequence[-1]:
            raise ArithmeticError("sequence failed to decrease")
        sequence.append(y)
        x = n - r/y
    return sequence


def check(n, r, sequence, slow=False):
    if not sequence or sequence[0] < n:
        raise ValueError("wrong first slope")
    run = 0
    for j, y in enumerate(sequence):
        if not (1 <= y < r and upper(y, r, slow) == y):
            raise ValueError("inadmissible slope")
        if j:
            z = sequence[j-1]
            raw = n - r/z
            if not raw <= y < z:
                raise ValueError("slope bounds failed")
            if raw < y:
                run = 0
        if gcd(y.numerator, r) in (1, r):
            run = 0
        else:
            run += 1
            if run > 2:
                raise ValueError("three intermediate gcds at equality")
    if n - r/sequence[-1] > 0:
        raise ValueError("terminal bound is positive")
    return len(sequence) + 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int, nargs="?")
    parser.add_argument("--slow", action="store_true")
    args = parser.parse_args()
    last = args.last if args.last is not None else args.first
    if not 4 <= args.first <= last:
        parser.error("require 4 <= first <= last")
    matches = []
    print("n r lower upper gap")
    for n in range(args.first, last+1):
        r = n*n//4 + 1
        lower = lower_bound(n, r)
        seq = construct(n, r, args.slow)
        try:
            bound = check(n, r, seq, args.slow)
        except ValueError as error:
            print(n, r, lower, "uncertified", error)
            continue
        if bound < lower:
            raise ArithmeticError("contradiction to the lower bound")
        if bound == lower:
            matches.append(n)
        print(n, r, lower, bound, bound-lower, flush=True)
        if last == args.first:
            print(" ".join(map(str, seq)))
    print("Sharp", *matches)


if __name__ == "__main__":
    main()
