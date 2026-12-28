"""Integral small derivatives for eight and nine generators.
See integral-small.md. Use Python 3.10+, NumPy and python-flint.
"""

from collections import defaultdict
from math import gcd
import sys
import numpy as np
from flint import fmpz_mat, nmod_mat

if not __debug__:
    raise RuntimeError("enable assertions")


def cyclic(P, Q, a, c, h, s=1, floor=True):
    B = []
    off = c
    lens = [(a * (i + 1)) // c - (a * i) // c for i in range(c)]
    if not floor:
        lens = lens[::-1]
    for t, d in enumerate(lens):
        B.append((t, 0, t, 1))
        if h or t:
            B.append((t, d, (t - 1) % c, 1 if t else h))
        B.extend((t, i, off + i - 1, 1) for i in range(1, d))
        off += d - 1
    assert off == a
    return B


def res(P, Q, a, c, h, l, s=1, floor=True):
    r = P * Q + 1
    B = cyclic(P, Q, a, c, h, s, floor)
    M = [defaultdict(int) for i in range(a * (Q * Q - 1))]
    for j in range(Q):
        d = r - Q + (j == 0)
        for t, ex, k, m in B:
            i0 = (j * (Q - 1) + max(0, j - 1)) * a + k
            for b in range(r - 1 - d):
                M[i0 + b * a][(j * c + t) * r + (b + d + 1 + s * Q * ex) % r] += m
            v = M[i0 + (r - 1 - d) * a]
            v[(j * c + t) * r + (d + s * Q * ex) % r] += l * m
            v[(((j - 1) % Q) * c + t) * r + (s * Q * ex) % r] += m * (
                (-1) ** Q if j == 0 else 1
            )
    return M, Q * c * r


def sec(P, Q, a, c, h, l, s=1, floor=True):
    r = P * Q + 1
    B = cyclic(P, Q, a, c, h, s, floor)
    M = [defaultdict(int) for i in range(c * r * r)]
    for t, ex, k, m in B:
        for j in range(Q + 1):
            z = (j - s * Q * ex) % r
            for b in range(r):
                w = b - (j == Q)
                M[(t * r + z) * r + w % r][((j % Q) * a + k) * r + b] += (
                    m * (l if j == Q else 1) * ((-1) ** (P * (Q + 1)) if w < 0 else 1)
                )
    return M, a * Q * r


def rows(M, n):
    """Use only unimodular pivots. Check the original sparse equations."""
    piv = {}
    for v in sorted(M, key=len):
        w = {i: t for i, t in v.items() if t}
        while w:
            i = next((j for j in w if j in piv), None)
            if i is None:
                i = next(j for j, t in w.items() if abs(t) == 1)
                e = w.pop(i)
                piv[i] = {j: e * t for j, t in w.items()}
                break
            e = w.pop(i)
            for j, t in piv[i].items():
                h = w.get(j, 0) - e * t
                if h:
                    w[j] = h
                else:
                    w.pop(j, None)
    assert len(M) == len(piv)
    print("unit pivots", len(M), "columns", n, "nullity", n - len(M), flush=True)
    # expand kernel on free columns
    f = [j for j in range(n) if j not in piv]
    B = [None] * n
    for i, j in enumerate(f):
        B[j] = {i: 1}
    for i, v in reversed(list(piv.items())):
        u = defaultdict(int)
        for j, t in v.items():
            if B[j] is None:
                raise AssertionError((j, i))
            for k, x in B[j].items():
                u[k] -= x * t
        B[i] = {k: x for k, x in u.items() if x}
    K = [{} for _ in f]
    for j, v in enumerate(B):
        for i, t in v.items():
            K[i][j] = t

    for w in M:
        residual = defaultdict(int)
        for j, x in w.items():
            for i, t in B[j].items():
                residual[i] += x * t
        assert not any(residual.values())
    return K


def omega(P, Q, s):
    p, q = (P, Q) if s > 0 else (Q, P)
    e = lambda n: -1 if n % 2 else 1
    S = [(i, 0, -q * i, e((q + 1) * i)) for i in range(p)] + [(p, 0, 1, 1)]
    S += [(i, q, x + q, m * e(q)) for i, _, x, m in S]
    S += [(i, j, j + (i == p), e(j)) for i in (0, p) for j in range(1, q)]
    K = [(j, 0, -p * (1 + j), e(j)) for j in range(q)] + [
        (0, j, j - p, e(j)) for j in range(1, p)
    ]
    opp = [(j, 0, -q * j, e(q * j)) for j in range(p)] + [
        (0, p, -q * p, e(p * (1 + q)))
    ]
    if s < 0:
        S = [(j, i, x, m) for i, j, x, m in S]
        K = [(j, i, z, m) for i, j, z, m in K]
        opp = [(i, 0, -i, 1) for i in range(q)] + [(0, 1, -q, e(q))]
    return S, K, opp


def matrices(P, Q, a, c, h, l, s, T, W=None, V=None):
    p, q = (P, Q) if s > 0 else (Q, P)
    r = p * q + 1
    n = p + q
    wc = (-1) ** (p * (q + 1))
    wi, wo = (1, p) if s > 0 else (p, 1)
    S, K, opp = omega(P, Q, s)
    D = defaultdict(lambda: defaultdict(int))
    for j, j0, z0, b0 in K:
        for j1, z1, a1, b1 in opp:
            if j0 != j1:
                continue
            for i, w, e, b2 in S:
                for inp in range(Q + 1):
                    if inp + i >= n:
                        continue
                    for out in range(n + 1):
                        val = T[out % n][inp + i] * (l if out == n else 1)
                        if not val:
                            continue
                        t = (-z0 - z1 - wo * w - wi * out) % r
                        dz, dv = divmod(a1 + e, r)
                        D[j, inp, t][dv] += val * b0 * b1 * b2 * (wc if dz % 2 else 1)
    B = cyclic(P, Q, a, c, h, s)
    if W is None:
        W = rows(*res(P, Q, a, c, h, l, s))
        V = rows(*sec(P, Q, a, c, h, l, s))
    if s < 0:
        V = V[::r]
    J = []
    for row in W:
        A = defaultdict(int)
        for t, ex, k, m in B:
            for j in range(Q):
                for b in range(r):
                    z = row.get((j * c + t) * r + b)
                    if z:
                        A[k, j, (b - s * Q * ex) % r] += m * z
        by = defaultdict(list)
        for (k, j, b), v in A.items():
            if v:
                by[k].append((j, b, v))
        J.append(by)
    M, N = [np.zeros((len(V), len(J), r), dtype=object) for _ in range(2)]
    for t0, V0 in enumerate(V):
        phi = []
        for index, v0 in V0.items():
            b = index // (a * r)
            k = index // r % a
            z = index % r

            def term(b, k, z, v):
                if s < 0:
                    z, v = q * z, v * ((-1) ** (q * z % 2))
                dz, z = divmod(z, r)
                return b, k, z, v * (wc if dz % 2 else 1)

            phi.append(term(b, k, z, v0))
            if b == 0:
                phi.append(term(Q, k, z - 1, v0 * l))
        for t1, row in enumerate(J):
            for b, k, z, v in phi:
                for j, t, h0 in row[k]:
                    if b == j == t == 0:
                        N[t0, t1, z] += v * h0
                    for w, m0 in D[j, b, (t * wi) % r].items():
                        M[t0, t1, (z + w) % r] += (
                            v * h0 * m0 * (wc if z + w >= r else 1)
                        )
    assert max(int(abs(A).max()) for A in (M, N)) <= 1000000
    return M.astype(np.int64), N.astype(np.int64)


def combine(L, R, wc):
    a, b = L
    c, d = R
    r = a.shape[2]
    c, d = c[:, :, -np.arange(r)], d[:, :, -np.arange(r)]
    c[:, :, 1:] *= wc
    d[:, :, 1:] *= wc
    assert 2 * r * 10**12 < 2**63
    F = np.einsum("ijk,lmk->iljm", a, d) + np.einsum("ijk,lmk->iljm", b, c)
    return F.reshape(len(a) * len(c), a.shape[1] * c.shape[1])


directions = {
    8: [
        [-1, 1, -1, 0, -1, 0, 0, 0],
        [1, 0, -1, -1, 0, -1, 0, 0],
        [1, -1, 1, 0, 0, 1, -1, 1],
        [-1, 0, -1, -1, -1, 1, 1, -1],
        [0, 1, -1, 0, 1, -1, 1, -1],
        [0, 0, 1, -1, 0, -1, 1, -1],
        [0, 0, -1, 0, 1, 1, -1, -1],
        [1, 1, 0, -1, 1, 0, 1, 1],
    ],
    9: [
        [-1, 1, -1, 0, -1, 0, 0, 0, 1],
        [0, -1, -1, 0, -1, 0, 0, 1, -1],
        [1, 0, 0, 1, -1, 1, -1, 0, -1],
        [-1, -1, 1, 1, -1, 0, 1, -1, 0],
        [1, -1, 1, -1, 0, 0, 1, -1, 0],
        [-1, 1, -1, 0, 0, -1, 0, 1, 1],
        [-1, -1, 1, 1, 0, -1, 1, 0, 1],
        [1, 1, 0, 1, 1, -1, 0, 0, 1],
        [0, 1, 0, 1, -1, 0, -1, 1, 0],
    ],
}


def check(n):
    p, q, a, c, b, d = {9: (5, 4, 38, 7, 47, 11), 8: (4, 4, 57, 13, 57, 13)}[n]
    T = directions[n]
    L = matrices(p, q, a, c, 1, 1, 1, T)
    R = matrices(q, p, b, d, 1, 1, -1, T)
    D = combine(L, R, (-1) ** (p * (q + 1)))
    assert D.shape == {9: (420, 486), 8: (833, 841)}[n]
    print(n, "size", D.shape, "max", int(abs(D).max()), flush=True)
    g = 0
    for prime in (2, 3):
        R, k = nmod_mat(D.tolist(), prime).rref()
        assert k == len(D)
        cols = []
        j = 0
        for t in range(k):
            while not R[t, j]:
                j += 1
            cols.append(j)
            j += 1
        det = int(fmpz_mat(D[:, cols].tolist()).det())
        assert det % prime
        g = gcd(g, det)
        print("selector", prime, "determinant", det, flush=True)
    print("gcd", g, flush=True)
    assert g == 1


if __name__ == "__main__":
    for n in map(int, sys.argv[1:]):
        check(n)
