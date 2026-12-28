"""Degree 27 on fifteen generators. See integral-fifteen.md.
Use Python 3 with NumPy and python-flint.
"""

from collections import defaultdict
from math import gcd
import numpy as np
from flint import fmpz_mat, nmod_mat
from integral_small import cyclic, res, sec, rows, matrices, combine
from early_eight import sparse, hnfkern
from lattice_paths import path

if not __debug__:
    raise RuntimeError("enable assertions")

T = [
    [-1, 1, -1, 0, -1, 0, 0, 0, 1, 0, -1, -1, 0, -1, 0],
    [0, 1, -1, 1, 0, 0, 1, -1, 1, -1, 0, -1, -1, -1, 1],
    [1, -1, 0, 1, -1, 0, 1, -1, 1, -1, 0, 0, 1, -1, 0],
    [-1, 1, -1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1],
    [1, 0, 1, 1, 1, 0, 1, 1, -1, 0, 0, 1, 0, 1, 0],
    [1, -1, 0, -1, 1, 0, 0, 1, -1, 0, 1, 1, 1, 1, 0],
    [-1, 0, 1, 1, -1, -1, 1, 0, 0, 0, 1, -1, 0, -1, 0],
    [1, 1, 1, 1, 0, 1, -1, -1, 1, -1, -1, -1, 1, 1, -1],
    [0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, -1, 0, 1, 1],
    [-1, 1, 1, -1, 0, -1, 0, 0, 1, 1, -1, 1, 0, 0, 0],
    [0, 0, -1, 1, 1, 1, 1, 0, 0, 1, -1, -1, 1, -1, 1],
    [1, -1, -1, 1, 0, -1, 1, -1, -1, -1, 0, -1, 0, -1, 0],
    [-1, 1, -1, 0, 0, -1, -1, -1, 0, 1, -1, 1, 0, 1, 1],
    [0, 0, 1, 0, 0, 0, -1, -1, 0, 0, 0, 0, -1, 0, -1],
    [0, 1, 1, -1, 1, 0, -1, -1, -1, 0, -1, -1, 1, -1, 0],
]


def res0(P, Q, a, c, h, l, s=1):
    r = P * Q + 1
    B = cyclic(P, Q, a, c, h, s)
    M = [defaultdict(int) for i in range(a * (Q * Q - 1))]
    I = []
    for j in range(Q):
        d = r - Q + (j == 0)
        for t, ex, k, m in B:
            i0 = (j * (Q - 1) + max(0, j - 1)) * a + k
            for b in range(r - 1 - d):
                I.append(
                    (
                        i0 + b * a,
                        (j * c + t) * r + (b + d + 1 + s * Q * ex) % r,
                        m,
                        r - 1 - d - b,
                    )
                )
            i = i0 + (r - 1 - d) * a
            I.append((i, (j * c + t) * r + (d + s * Q * ex) % r, l * m, r - d))
            I.append(
                (
                    i,
                    (((j - 1) % Q) * c + t) * r + (s * Q * ex) % r,
                    m * ((-1) ** Q if j == 0 else 1),
                    0,
                )
            )
    n = Q * c * r
    L = [defaultdict(int) for i in range(n)]
    for i, j, v, ex in I:
        M[i][j] += v
        L[j][i] += v
    X, x = sparse(M, n)
    Y, y = sparse(L, len(M))
    assert n - x == len(M) - y
    print("res", len(M), n, x, y, flush=True)

    assert M == res(P, Q, a, c, h, l, s)[0]
    assert (x, y) == (21, 9)
    for mat, B0 in [(M, X), (L, Y)]:
        for row in mat:
            test = defaultdict(int)
            for j, z in row.items():
                for k, val in B0[j].items():
                    test[k] += val * z
            assert not any(test.values())
    E = [defaultdict(int) for i in range(y)]
    for i, j, v, ex in I:
        z = j - j % r + (j - 3) % r
        for k, b in Y[i].items():
            for h0, d in X[z].items():
                E[k][h0] += b * d * ex * v
    K = fmpz_mat(hnfkern(E, x)).lll().tolist()
    W = []
    for row in K:
        assert all(sum(row[j] * v for j, v in w.items()) == 0 for w in E)
        w = {}
        for j, d in enumerate(X):
            v = sum(int(row[t]) * coeff for t, coeff in d.items())
            if v:
                w[j] = v
        assert all(sum(w.get(j, 0) * v for j, v in t.items()) == 0 for t in M)
        W.append(w)
    assert len(W) == 12
    return W


def check():
    path(15, 139, 17, 36, 5)
    right = 7, 8, 36, 5, 1, 1, -1
    left = 8, 7, 139, 17, 1, 1, 1
    W = res0(*right)
    V = rows(*sec(*right))
    assert len(V) == 171
    R = matrices(*right, T, W, V)
    X = rows(*res(*left))
    Y = rows(*sec(*left))
    assert len(X) == 111 and len(Y) == 228
    L = matrices(*left, T, X, Y[::57])
    assert L[0].shape == (4, 111, 57) and R[0].shape == (3, 12, 57)
    # u^57=1, multiply each chosen left section by each power of u
    U = [np.concatenate([np.roll(A, i, axis=-1) for i in range(57)], axis=0) for A in L]
    D = combine(U, R, 1)
    assert D.shape == (684, 1332)
    print("size", D.shape, "max", abs(D).max(), flush=True)
    g = 0
    for prime in (2, 3, 5, 7, 11, 13, 17):
        H, k = nmod_mat(D.tolist(), prime).rref()
        if k < len(D):
            continue
        cols = []
        j = 0
        for t in range(k):
            while not H[t, j]:
                j += 1
            cols.append(j)
            j += 1
        det = int(fmpz_mat(D[:, cols].tolist()).det())
        assert det % prime
        g = gcd(g, det)
        print("selector", prime, "determinant", det, flush=True)
        if g == 1:
            break
    print("gcd", g, flush=True)
    assert g == 1


if __name__ == "__main__":
    check()
