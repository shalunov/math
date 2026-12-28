"""Verify the slope inputs to the two outer lattice modifications.
Run python3 lattice_paths.py 9
"""
from fractions import Fraction as F
from runpy import run_path
from pathlib import Path
from math import gcd
import sys
cases = {9: (38, 7, 47, 11)}

api = run_path(str(Path(__file__).with_name("endpoint-spectrum.py")))
upper = api["upper"]


def path(n, a, c, a1, c1, *unused):
    assert n % 2 == 1 and gcd(a, c) == gcd(a1, c1) == 1
    p, q = (n+1)//2, n//2
    r = p*q+1
    D = api["lower_bound"](n, r)
    j, u = divmod(D, 3)
    h = j+2
    k = D-2*h
    assert u < 2 and k >= 0
    f = lambda x: n-F(r)/x
    it = api["spectra"](n)
    spec = [next(it) for _ in range(h)]
    assert min(map(min, spec)) > 1
    assert min(spec[j-1]) >= p and max(spec[j-1]) <= F(r, q)
    assert set(spec[j]) == {F(p), f(p)}
    assert set(spec[j+1]) == {f(p), f(f(p))}
    x, y = F(a, c), F(a1, c1)
    sigma = n-y
    assert x > max(spec[j-2])
    assert upper(x, r, True) == x and upper(y, r, True) == y
    assert p < f(x) < F(r, q) and q < f(y) < F(r, p)
    assert f(f(p)) < sigma < f(p)
    assert f(x)*f(y) < r
    z = sigma
    slopes = []
    for i in range(k+1):
        b = upper(F(int(100000*z)+1,100000), r)
        assert z < b < r and upper(b, r, True) == b
        slopes.append(b)
        z = f(b)
    assert sigma*slopes[-1] < r
    print("n", n, "D", D, "h", h, "pre-max", max(spec[j-2]),
          "x", x, "y", y, "sigma", sigma)
    print("bounds", *slopes)


if __name__ == "__main__":
    for n in map(int, sys.argv[1:]):
        path(n, *cases[n])
