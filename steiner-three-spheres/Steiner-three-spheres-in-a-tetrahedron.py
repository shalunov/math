#!/usr/bin/env python3
"""Finite-field checks for Steiner's three spheres. Python 3.9+, no packages.
The coefficient lists below are in DESCENDING order; Poly stores ascending.
"""
from math import prod

class Poly(tuple):
    def __new__(cls, data):
        if isinstance(data, int):
            data = [data]
        a = [t % p for t in data]
        while a and not a[-1]:
            a.pop()
        return tuple.__new__(cls, a)
    def __add__(self, other):
        a = [*self]
        for i, c in enumerate(Poly(other)):
            if i == len(a):
                a.append(c)
            else:
                a[i] += c
        return Poly(a)
    __radd__ = __add__
    def __neg__(self):
        return Poly(-t for t in self)
    def __sub__(self, other):
        return self + (-other)
    def __rsub__(self, other):
        return (-self) + other
    def __mul__(self, other):
        b = Poly(other)
        a = [0] * (len(self) + len(b))
        for i, c in enumerate(self):
            for j, d in enumerate(b):
                a[i+j] += c*d
        return Poly(a)
    __rmul__ = __mul__
    def monic(self):
        return self * pow(self[-1], -1, p)
    def __mod__(self, other):
        a = self
        b = other.monic()
        while len(a) >= len(b):
            a -= b * Poly([0]*(len(a)-len(b)) + [a[-1]])
        return a

def gcd(a, b):
    while b:
        a, b = b, a % b
    return a.monic()

def irreducible(f):
    # gcd(f, X^(p^i)-X) rules out every factor of degree i <= deg(f)/2.
    z = x
    for i in range(1, (len(f)-1)//2 + 1):
        t = Poly(1)
        for j in range(p):
            t = (t*z) % f
        z = t
        if gcd(f, z-x) != Poly(1):
            return False
    return True

def elimination():
    a, b = 2125, 288
    h1, h3, h4 = 3912, 1208, -1158
    A = a*x*x + b*(x-1)
    B3, B4 = h3*x + b, h4*x + b
    p1, p0 = h1, -h3*x
    q1, q0 = h4*x, 2*A + b
    g2 = a*q1*q1 + B3*p1*q1 + A*p1*p1
    g1 = 2*a*q1*q0 + B3*(p0*q1+p1*q0) + 2*A*p1*p0
    g0 = a*q0*q0 + B3*p0*q0 + A*p0*p0
    r, t = a*g1 - B4*g2, a*g0 - A*g2
    return a*t*t - B4*r*t + A*r*r

for p, leading, factors in [
    (11, 10, [[1,-1,1,4,4,2,0,5,-1]]),
    (19,  7, [[1,0], [1,5,8], [1,9,8,-9,7,-2]]),
]:
    x = Poly([0,1])
    F = elimination()
    fs = [Poly(reversed(v)) for v in factors]
    if not (len(F) == 9 and F[-1] == leading and
            F.monic() == prod(fs, start=Poly(1)) and
            len(fs) == len(set(fs)) and all(map(irreducible, fs))):
        raise RuntimeError(f"Verification failed modulo {p}")
    print(f"p={p}: leading coefficient {leading}, squarefree, degrees",
          [len(f)-1 for f in fs])

