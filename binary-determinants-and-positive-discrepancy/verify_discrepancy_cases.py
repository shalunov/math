#!/usr/bin/env python3
"""Finite small cases for Binary Determinants and Positive Discrepancy.
Pure Python 3.9+, integer arithmetic only; no input files or network.
"""
from collections import Counter
from math import gcd


def atoms(s):
    """Counts by degree of irreducible regular multicovers on [s]."""
    cols = list(range(1, 1 << s))
    def item(v, d):
        return v, sum(1 << j for j in v), d
    def le(t, v, mask):
        return not (t[1] & ~mask) and all(y <= v.get(x, 0) for x,y in t[0].items())
    A = [item({j:1}, 0) for j in cols]
    for i in range(1, s):
        P, N, Z = [], [], []
        for v, mask, _ in A:
            d = sum(y * (((j >> i) & 1) - (j & 1)) for j,y in v.items())
            (P if d>0 else N if d<0 else Z).append((v, mask, d))
        p = q = 0
        while p<len(P) or q<len(N):
            if p<len(P):
                x, Y = P[p], N[:q]
                p += 1
            else:
                x, Y = N[q], P[:p]
                q += 1
            for y in Y:
                v = x[0].copy()
                for j, a in y[0].items():
                    v[j] = v.get(j, 0)+a
                mask, d = x[1]|y[1], x[2]+y[2]
                C = P if d>0 else N if d<0 else Z
                if d and any(le(t,v,mask) for t in Z):
                    continue
                if any(abs(t[2])<=abs(d) and le(t,v,mask) for t in C):
                    continue
                C.append((v, mask, d))
        A = [x for x in Z if all(t is x or not le(t,x[0],x[1]) for t in Z)]
    return Counter(sum(a for j,a in v.items() if j&1) for v,_,_ in A)


def det(a):
    """Laplace recurrence on subsets expansion in last row."""
    d = [1]
    for mask in range(1,1<<len(a)):
        k = bin(mask).count('1')
        sign, val = (-1)**(k+1), 0
        for j in range(len(a)):
            if mask>>j&1:
                if a[k-1]>>j&1:
                    val += sign*d[mask ^ (1<<j)]
                sign = -sign
        d.append(val)
    return d[-1]


def witness(h, a, w):
    if gcd(*w) != 1 or min(w)<=0 or len(a)!=len(w) or abs(det(a))!=h:
        raise ValueError('bad witness',h)
    for row in a:
        if row >= 1<<len(w) or sum(z for j,z in enumerate(w) if row>>j&1)!=h:
            raise ValueError('bad equation',h,row)
    print(f"order {len(a)}: determinant {det(a)}, positive solution denominator {h}")


if __name__=='__main__':
    for s in range(1,6):
        c=atoms(s)
        print(f"order {s}: {sorted(c.items())}")
        if max(c)!=[1,1,2,3,5][s-1]:
            raise ValueError(s,c)
    witness(5,[28,26,25,23,15],[1,1,1,2,2])
    witness(7,[56,52,50,49,47,31],[1,1,1,1,3,3])
    witness(8,[56,54,53,51,47,31],[1,1,1,2,3,3])
    witness(9,[56,52,51,46,45,31],[1,1,2,2,3,4])
    witness(283,[450,527,229,341,913,872,123,444,630,732],[69,67,52,39,8,34,66,62,88,56])
    witness(269,[12,1270,1861,918,469,693,360,1432,600,712,1035],[47,41,100,169,26,30,34,26,36,40,12])

