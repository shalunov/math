"""Exact generic endpoint slopes of the common elliptic construction.
Usage: python3 endpoint-spectrum.py 7 8 84 [--verbose]
"""
from collections import Counter
from fractions import Fraction
from math import gcd
from pathlib import Path
from runpy import run_path
import argparse

api = run_path(str(Path(__file__).with_name("general-slopes.py")))
upper = api["upper"]
lower_bound = api["lower_bound"]


def advance(n, r, spectrum):
    out = Counter()
    for x, mult in spectrum.items():
        a, b = x.numerator, x.denominator
        if a <= 0:
            continue
        if a <= b:
            out[Fraction(n-r)] += a*mult
            continue
        right = upper(x, r)
        if right == x:
            out[n-r/x] += gcd(a, r)*mult
            continue
        left = r/upper(r/x, r)
        p, q = left.numerator, left.denominator
        u, v = right.numerator, right.denominator
        g = gcd(p, r)
        e = r//g
        if not (left < x < right and u*q-p*v == 1 and
                ((p % r == 0) != (u % r == 0))):
            raise ArithmeticError("gap endpoints")
        out[n-r/right] += e*(a*q-b*p)*mult
        out[n-r/left] += g*(b*u-a*v)*mult
    # Independent checks using the ranks of ordinary evaluations.
    sections = sum(max(0,x.numerator)*m for x, m in spectrum.items())
    lost = r*sum(max(0,min(x.numerator,x.denominator))*m
                 for x, m in spectrum.items())
    if sum(x.denominator*m for x, m in out.items()) != sections:
        raise ArithmeticError("rank")
    if sum(x.numerator*m for x, m in out.items()) != n*sections-lost:
        raise ArithmeticError("degree")
    return out


def spectra(n):
    if n < 4:
        raise ValueError("n must be at least four")
    r = n*n//4+1
    spectrum = Counter({Fraction(n):1})
    while spectrum:
        yield spectrum
        spectrum = advance(n, r, spectrum)


def study(n, verbose=False):
    r = n*n//4+1
    D = lower_bound(n, r)
    a, b = 1, n
    first = None
    old, last = 1, n
    for i, s in enumerate(spectra(n), 1):
        h = sum(max(0,x.numerator)*m for x, m in s.items())
        if i == 1:
            defect = 0
        else:
            defect = h - n*last + r*old
            old, last = last, h
        if defect < 0 or (i < D and h < b):
            raise ArithmeticError("lower bound")
        if defect and first is None:
            first = i
        if verbose:
            print("degree",i,"h",h,"defect",defect,"slopes",
                  " ".join(f"{x}({m})" for x,m in sorted(s.items())))
        if i == D:
            target = h
        a, b = b, n*b-r*a
    if i != len(api["construct"](n,r))+1 or h:
        raise ArithmeticError("vanishing degree")
    print("n",n,"D",D,"D_E",i,"first defect",first,
          "h_D",target if target.bit_length() < 512
          else f"positive ({target.bit_length()} bits)")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("n", type=int, nargs="+")
    ap.add_argument("--verbose", action="store_true")
    for n in (args := ap.parse_args()).n:
        study(n, args.verbose)
