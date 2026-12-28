"""Integral comparison certificates for lengths 28 and 31, n=15 and 17.
Python 3, python-flint and the local path scripts. See last-odd.md.
"""

from runpy import run_path
from fractions import Fraction as F
from pathlib import Path
from flint import fmpz_mat, nmod_mat
from collections import defaultdict
from itertools import product
from math import gcd


# Keys record (power of pole coordinate, power of label xi), both modulo r.
def mul(f, g):
    out = defaultdict(int)
    for (x, u), a in f.items():
        for (y, v), b in g.items():
            out[(x + y) % r, (u + v) % r] += a * b
    return dict(out)


def add(f, g):
    out = defaultdict(int, f)
    for k, v in g.items():
        out[k] += v
    return dict(out)


def mon(x=0, u=0, a=1):
    return {(x % r, u % r): a}


def mpow(m, k):
    (x, u), a = next(iter(m.items()))
    if k < 0:
        assert abs(a) == 1
    return mon(x * k, u * k, a**k if k >= 0 else a**-k)


def geo(m, d):
    out = {}
    for i in range(d + 1):
        out = add(out, mpow(m, i))
    return out


def many(*L):
    x = mon()
    for y in L:
        x = mul(x, y)
    return x


def gen(Q):
    global p, q, r, u, v, t, tp
    p = Q + 1
    q = Q
    r = p * q + 1
    u = mon(0, 1, (-1) ** p)
    v = mon(0, q, (-1) ** q)
    t = mul(u, mon(0, 0, -1))
    tp = mul(v, mon(0, 0, -1))


# Constant on the marks after multiplying by the e-th power of the pole.
def inside(f, e=0):
    return {(0, k): v for (x, k), v in f.items() if x == (-e) % r and v}


def arr(f):
    return [f.get((0, i), 0) for i in range(r)]


# Equation (2) of forty-nine-projection.md. Use z=None for the primary
# and z=0 for the interpolated left high value in the limit.
def varied(g, z=None, right=False):
    if not right:
        m, w, T = p, q, t
        W0 = geo(mul(mon(1, 0, -1), mpow(v, -1)), p)
        W1 = add(mon(), mul(mon(p), u))
        S = geo(mul(t, mon(p)), q)
        if z is not None:
            S = add(
                mul(S, add(mon(), mul(u, mon(0, 0, z**p)))),
                mul(
                    add(mon(), mul(v, mon(p * q))),
                    add(geo(mul(mon(0, 0, -z), mpow(v, -1)), p - 1), mon(0, 0, -1)),
                ),
            )
        F = many(g, mon(-p), S)
    else:
        assert z is None
        m, w, T = q, p, tp
        W0 = geo(mul(mon(-1, 0, -1), mpow(u, -1)), q)
        W1 = add(mon(), mul(mon(-q, 0, (-1) ** q), mpow(u, -q)))
        S = geo(mul(mon(-q, 0, -1), mpow(v, -1)), p)
        F = many(g, mon(-1), S)
    if z is None:
        F = mul(F, geo(mul(T, mon(-w)), m))
        b = mpow(T, -m)
    else:
        F = mul(F, add(mon(1), mon(0, 0, -z)))
        b = mon(0, 0, -z)
    F0 = mul(F, W0)
    F1 = mul(F, W1)
    out = []
    for d in range(m):
        R = inside(F0, w * d)
        for k in range(1, w + 1):
            j = (k - d + m - 1) // m
            d0 = d - k + m * j
            a = inside(F0, w * d0 + 1) if k == w else inside(F1, w * d0 - m * k)
            R = add(R, mul(a, mpow(b, j)))
        out.append(R)
    return out, b


# Projected right primary group. An invertible label multiplier is removed.
def projection(Q, seed, z):
    gen(Q)
    rng = iter(coeffs[seed])

    def poly():
        return {(i, 0): next(rng) for i in range(1, p + q)}

    g = poly()
    L, b = varied(g)
    R, c = varied(g, right=True)
    H = [varied(poly(), zz) for zz in z]
    jL = range(2 if q == 8 else 3)
    jR = range(2 if q == 8 else 4)
    m = []
    for j, d in product(jL, range(p)):
        for jp, e in [(a, b) for a in jR for b in range(q)] + (
            [(2, e) for e in range(2, q)] if q == 8 else []
        ):
            N = mpow(tp, -q * jp + e)
            X = add(
                many(L[d], mpow(b, j), N), many(R[e], mpow(c, jp), mpow(t, -p * j + d))
            )
            row = arr(X)
            for A, f in H:
                row += arr(many(A[d], mpow(f, j), N))
            m.append(row)
    return m


# Columns are powers modulo S.
def Smini(seed, T=5):
    gen(8)
    A = 3
    rng = iter(coeffs[seed])
    S = [1] + [0] * q + [next(rng) for i in range(q + 1, r - q)] + [0] * q + [1]
    assert len(S) == r + 1
    h = [1] + [0] * (r - 1)
    out = []
    for j in range(q * (p + q + T + 1)):
        if j % q < A:
            out.append(h)
        h = [i - h[-1] * a for i, a in zip([0] + h[:-1], S[:-1])]
    return list(zip(*out))


# Right high group, equation (2) in odd-moments.md times powers U^0,...,U^4.
def high(seed, z, T=5):
    gen(8)
    rng = iter(coeffs[seed])
    U = mon(0, -1)
    out = []
    for zz in z:
        g = {(i, 0): next(rng) for i in range(1, p + q)}
        R = mon(-1, -1)
        S = many(
            geo(R, q),
            geo(mul(mon(0, 0, -1), mpow(R, q)), p),
            add(mon(), mon(0, q, zz**q)),
        )
        for i in range(1, q):
            S = add(
                S,
                mul(
                    mon(-i, 0, zz**i),
                    add(mpow(R, q - i), mul(mon(0, 0, -1), mpow(R, -i - 1))),
                ),
            )
        F = many(g, add(mon(), mon(-1, 0, -zz)), S)
        for d in range(q):
            c = inside(F, p * d)
            for i in range(T):
                out.append(arr(mul(c, mpow(U, i))))
    return out


# Modular elimination only selects rows. Determinants are over ZZ.
def first(M, prime=2):
    R, rank = nmod_mat(M, prime).transpose().rref()
    assert rank == len(M[0]), rank
    J = []
    for i in range(rank):
        j = J[-1] + 1 if J else 0
        while not R[i, j]:
            j += 1
        J.append(j)
    det = int(fmpz_mat([M[j] for j in J]).det())
    assert det % prime
    return J, det


coeffs = [
    [
        0,
        0,
        -1,
        0,
        1,
        0,
        0,
        0,
        0,
        0,
        1,
        -1,
        1,
        -1,
        0,
        -1,
        -1,
        1,
        0,
        1,
        1,
        1,
        -1,
        0,
        -1,
        1,
        -1,
        1,
        0,
        0,
        1,
        -1,
        0,
        0,
        0,
        1,
        1,
        -1,
        1,
        0,
        0,
        1,
        0,
        -1,
        1,
        -1,
        -1,
        1,
        0,
        1,
        1,
        1,
        -1,
        1,
        0,
        0,
    ],
    [
        -1,
        1,
        -1,
        0,
        -1,
        0,
        0,
        0,
        1,
        0,
        -1,
        -1,
        0,
        -1,
        0,
        0,
        1,
        -1,
        1,
        0,
        0,
        1,
        -1,
        1,
        -1,
        0,
        -1,
        -1,
        -1,
        1,
        1,
        -1,
        0,
        1,
        -1,
        0,
        1,
        -1,
        1,
        -1,
        0,
        0,
        1,
        -1,
        0,
        -1,
        1,
        -1,
        0,
        0,
        -1,
        0,
        1,
        1,
        -1,
        -1,
    ],
    [
        -1,
        -1,
        -1,
        0,
        -1,
        1,
        1,
        0,
        0,
        1,
        -1,
        1,
        -1,
        1,
        1,
        -1,
        0,
        1,
        0,
        1,
        1,
        0,
        1,
        0,
        1,
        0,
        -1,
        -1,
        0,
        0,
        0,
        0,
        0,
        1,
        -1,
        1,
        -1,
        -1,
        -1,
        -1,
        -1,
        0,
        -1,
        -1,
        1,
        1,
        0,
        1,
        1,
        1,
        -1,
        0,
        0,
        1,
        1,
        0,
    ],
]


def trials(label, make, count):
    common = 0
    for i in range(count):
        M = make(i)
        prime = 2 if not i else 10007
        J, d = first(M, prime)
        common = gcd(common, d)
        print(
            label,
            "size",
            len(M),
            len(M[0]),
            "input",
            i,
            "pivot prime",
            prime,
            "det",
            d,
            "gcd",
            common,
        )
    assert common == 1


def path(n):
    api = run_path(str(Path(__file__).with_name("endpoint-spectrum.py")))
    q = n // 2
    p = q + 1
    r = p * q + 1
    D = api["lower_bound"](n, r)
    j, u = divmod(D + 1, 3)
    k = j + u - 4
    assert u == 1 and (n, D) in ((15, 27), (17, 30))
    f = lambda a: n - r / a
    upper = api["upper"]
    x = p + F(1, 5)
    y = q + F(1, 7)
    for i, s in enumerate(api["spectra"](n), 1):
        assert min(s) > 1
        if i >= j - 1:
            print("n", n, "length", i, "min", min(s), "max", max(s))
        if i == j - 1:
            assert max(s) < x
        if i == j:
            assert p <= min(s) <= max(s) <= F(r, q)
        if i == j + 1:
            assert set(s) == {F(p), f(F(p))}
        if i == j + 2:
            assert set(s) == {f(F(p)), f(f(F(p)))}
            break
    assert i == j + 2
    for a in (F(p), f(F(p)), x, y):
        assert upper(a, r) == a
    assert p < f(x) < F(r, q) and q < f(y) < F(r, p)
    sigma = n - y
    assert f(f(F(p))) < sigma < f(F(p))
    den = 100000
    z = sigma
    path = []
    for i in range(k + 1):
        a = upper(F(int(z * den) + 1, den), r)
        assert z < a < r and upper(a, r) == a
        path.append(str(a))
        z = f(a)
    print("middle", *path, "final slack", r - a * sigma)
    assert a * sigma < r


if __name__ == "__main__":
    path(15)
    path(17)
    trials("15 projected", lambda i: projection(7, i, [0]), 2)
    trials("17 projected", lambda i: projection(8, i, [0, 0]), 2)
    trials("17 interpolation", Smini, 3)
    trials("17 high", lambda i: high(i, [0, 1]), 2)
