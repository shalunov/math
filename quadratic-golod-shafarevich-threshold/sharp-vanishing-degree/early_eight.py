"""Integral first-order calculation for the earlier comparison at eight.
See early-eight.md and early-eight-resolution.md. Python 3, NumPy, python-flint.
"""

from collections import defaultdict
from math import gcd
import numpy as np
from flint import fmpz_mat, nmod_mat
from integral_small import cyclic, directions

if not __debug__:
    raise RuntimeError("enable assertions")
params = [(6, 3, 8, 1, 1, 1), (3, 6, 43, 13, 1, 1)]
ts = [(0, 3, 1), (0, 9, 1)]


def sparse(M, n):
    piv = {}
    for v in sorted(M, key=len):
        w = {i: t for i, t in v.items() if t}
        while w:
            i = next((j for j in w if j in piv), None)
            if i is None:
                if not any(abs(t) == 1 for t in w.values()):
                    raise ValueError(w)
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
    f = [j for j in range(n) if j not in piv]
    B = [None] * n
    for i, j in enumerate(f):
        B[j] = {i: 1}
    for i, v in reversed(list(piv.items())):
        u = defaultdict(int)
        for j, t in v.items():
            for k, x in B[j].items():
                u[k] -= x * t
        B[i] = {k: x for k, x in u.items() if x}
    return B, len(f)


def systems(P, Q, a, c, h, l, first):
    r = 17
    eta = -1 if P == 6 else 1
    wr = 1 if P == 6 else -1
    d = 8 - P
    B = cyclic(P, Q, a, c, h)
    # terms i,j,val, exponent of z, exponent of w
    items = []
    if first:
        m, n = Q * c * r, (Q * d + 1) * a
        for t, ex, k, v in B:
            for j in range(Q):
                for ei in range(d + 1 + (j == 0)):
                    if ei == 0:
                        z = j
                        coeff = v
                    elif ei == d + (j == 0):
                        z = (j - 1) % Q
                        coeff = v * l * (eta if j == 0 else 1)
                    else:
                        z = Q + j * (d - 1) + (j > 0) + ei - 1
                        coeff = v
                    row = (j * c + t) * r + (Q * ex + ei) % r
                    items.append((row, z * a + k, coeff, ex, ei))
    else:
        m, n = d * a * r, c * r * r
        for t, ex, k, v in B:
            for b in range(r):
                for ei in range(d + 1):
                    i = ei % d
                    row = (i * a + k) * r + b
                    col = (t * r + (-Q * ex - ei) % r) * r + (b - (ei == 0)) % r
                    coeff = v * (l if ei == d else wr if ei == b == 0 else 1)
                    items.append((row, col, coeff, ex, ei))
    return m, n, items


def prepare(P, Q, a, c, h, l, first):
    m, n, I = systems(P, Q, a, c, h, l, first)
    M = [defaultdict(int) for i in range(m)]
    L = [defaultdict(int) for i in range(n)]
    for i, j, v, a, b in I:
        M[i][j] += v
        L[j][i] += v
    X, x = sparse(M, n)
    Y, y = sparse(L, m)
    assert m - y == n - x
    print(
        "section" if first else "residue", m, n, "kernel", x, "cokernel", y, flush=True
    )
    d = 1 if first else 17
    assert m - y == d * expected[P, first]
    for mat, Z in [(M, X), (L, Y)]:
        for row in mat:
            test = defaultdict(int)
            for j, z in row.items():
                for k, val in Z[j].items():
                    test[k] += val * z
            assert not any(test.values())
    DD = {}
    for var, t, _ in ts:
        S = [defaultdict(int) for i in range(y)]
        shift = t * (3 if P == 6 else 1) % 17
        for i, j, v, a, b in I:
            coeff = v * (a if (P == 6) == (var == 0) else b)
            if not coeff:
                continue
            if first:
                if not X[j]:
                    continue
                z = Y[i - i % 17 + (i + shift) % 17]
                u = X[j]
            else:
                if not Y[i]:
                    continue
                z = Y[i]
                u = X[j // 289 * 289 + ((j // 17 - shift) % 17) * 17 + j % 17]
            for k, m0 in z.items():
                for w, r in u.items():
                    S[k][w] += coeff * m0 * r
        DD[var, t] = [{k: v for k, v in w.items() if v} for w in S]
    return X, x, Y, y, DD


def use(U, ts):
    X, x, Y, y, DD = U
    S = [defaultdict(int) for i in range(y)]
    for a, b, t in ts:
        for i, w in enumerate(DD[a, b]):
            for k, v in w.items():
                S[i][k] += t * v
    return S, x


def pre():
    return [
        prepare(*kw, f)
        for kw in [(6, 3, 8, 1, 1, 1), (3, 6, 43, 13, 1, 1)]
        for f in (True, False)
    ]


def incidence(kw, first):
    m, n, I = systems(*kw, first)
    q = 1 if first else 17
    sets = [set() for i in range(m // q)]
    for i, j, *unused in I:
        sets[i // q].add(j // q)

    def match(skip=None):
        used = {}

        def visit(i):
            for j in sets[i]:
                if j == skip or j in seen:
                    continue
                seen.add(j)
                if j not in used or visit(used[j]):
                    used[j] = i
                    return True
            return False

        for i in range(len(sets)):
            seen = set()
            visit(i)
        return len(used)

    a = match()
    assert expected[kw[0], first] == a
    P, Q, b, c, h, l = kw
    check = (
        range(b)
        if first
        else {t * 17 + (-Q * ex) % 17 for t, ex, k, m0 in cyclic(P, Q, b, c, h)}
    )
    freedom = {j for j in check if match(j) == a}
    print("match", first, m // q, n // q, a, len(freedom), flush=True)
    return freedom


expected = {(6, True): 49, (6, False): 15, (3, True): 1307, (3, False): 212}


def supports():
    for kw in params:
        f = incidence(kw, True)
        D = incidence(kw, False)
        P, R, a, c, h, l = kw
        B = cyclic(P, R, a, c, h)
        left = [k for k in f if k < a]
        right = [k for t, ex, k, m in B if t * 17 + (-R * ex) % 17 in D]
        assert not set(left) & set(right)
        print("possible support of section at zero", sorted(left), flush=True)


def hnfkern(E, k):
    F = fmpz_mat([[w.get(i, 0) for i in range(k)] for w in E])
    h, B = F.transpose().hnf(transform=True)
    assert B * F.transpose() == h
    n = len(E)
    assert all(h[i, j] == int(i == j) for i in range(k) for j in range(n))
    print("unimodular reduction", n, k, flush=True)
    return B.tolist()[n:]


def restrict(U, ts):
    X, x, Y, y, DD = U
    K = hnfkern(*use(U, ts))
    K = fmpz_mat(K).lll().tolist()
    E, cols = use(U, ts)
    assert len(K) == cols - len(E)
    for w in K:
        assert all(sum(w[i] * v for i, v in d.items()) == 0 for d in E)
    out = []
    for w in K:
        v = {}
        for j, d in enumerate(X):
            h = sum(int(w[t]) * m for t, m in d.items())
            if h:
                v[j] = h
        out.append(v)
    return out


def omega(first):
    # terms i,j,x,y,c
    S = [(0, 0, 0, 0, 1), (0, 0, 5, 2, -1)]
    S += [(2, 5, x, y, c) for i, j, x, y, c in S]
    S += [(0, j, j, 0, (-1) ** j) for j in range(1, 6)] + [
        (0, j, j - 1, 3, (-1) ** (j - 1)) for j in range(1, 6)
    ]
    S += [
        (1, 0, 0, 1, -1),
        (1, 0, 6, 0, 1),
        (2, 0, 0, 2, 1),
        (2, 0, 6, 1, -1),
        (1, 1, 1, 1, -1),
        (1, 1, 6, 3, 1),
    ]
    # K x,v,c
    K = [(-i, 6 - i, (-1) ** (6 - i)) for i in range(1, 7)] + [(-12, -6, -1)]
    # O = j,x,v,c
    O = [(j, 0, j, 1) for j in range(6)] + [(0, 6, 6, 1)]
    if not first:
        S = [(j, i, y, x, c) for i, j, x, y, c in S]
        O = [(j, 0, 6 * j, 1) for j in range(3)] + [(0, 1, 1, 1)]
    return S, K, O


def matrices(left, F, R, T):
    P, Q, a, c, h, l = (6, 3, 8, 1, 1, 1) if left else (3, 6, 43, 13, 1, 1)
    wi, wo = (1, 6) if left else (6, 1)
    eta = -1 if left else 1
    S, K, O = omega(left)
    D = defaultdict(lambda: defaultdict(int))
    for z0, e0, m0 in K:
        for j0, z1, e1, m1 in O:
            for i, j, x, y, m in S:
                if j != j0:
                    continue
                for ei in range(8 - P + 1 + (i == 0)):
                    if ei + x >= 8:
                        continue
                    for out in range(9):
                        a0 = T[out % 8][ei + x]
                        if not a0:
                            continue
                        t = (-z0 - z1 - wo * y - wi * out) % 17
                        D[i, ei, t][(e0 + e1) % 17] += (
                            m0 * m1 * m * a0 * ((-1) ** ((e0 + e1) // 17 % 2))
                        )
    B = cyclic(P, Q, a, c, h)
    rows = []
    for row in R:
        A = defaultdict(int)
        for t, ex, k, m in B:
            for idx, val in row.items():
                if idx // 289 != t:
                    continue
                b = idx // 17 % 17
                z = idx % 17 * (6 if left else 1)
                A[k, (b + Q * ex) % 17, z % 17] += m * val * ((-1) ** (z // 17 % 2))
        by = defaultdict(list)
        for (k, b, z), v in A.items():
            if v:
                by[k].append((b, z, v))
        rows.append(by)
    out = []
    d = 8 - P
    for col in F:
        phi = []
        for i in range(Q):
            for k in range(a):
                for ei in range(d + 1 + (i == 0)):
                    if ei == 0:
                        z = i
                        coeff = 1
                    elif ei == d + (i == 0):
                        z = (i - 1) % Q
                        coeff = l * (eta if i == 0 else 1)
                    else:
                        z = Q + i * (d - 1) + (i > 0) + ei - 1
                        coeff = 1
                    if z * a + k in col:
                        phi.append((i, k, ei, col[z * a + k] * coeff))
        values = []
        for row in rows:
            M, N = [0] * 17, [0] * 17
            for i, k, ei, u in phi:
                for t, z, h0 in row[k]:
                    if i == ei == t == 0:
                        N[z] += u * h0
                    for w, x in D[i, ei, t * wi % 17].items():
                        M[(z + w) % 17] += u * h0 * x * (-1 if z + w >= 17 else 1)
            values.append((M, N))
        out.append(values)
    return out


def combine(L, R):
    return [
        [
            sum(
                (a[i] * d[-i] + b[i] * c[-i]) * (1 if i == 0 else -1) for i in range(17)
            )
            for a, b in u
            for c, d in v
        ]
        for u in L
        for v in R
    ]


def lift(idx, ts, U):
    k = idx // 2
    P, R, a, c, h, l = params[k]
    first = idx % 2 == 0
    vals = restrict(U, ts)
    m, n, I = systems(P, R, a, c, h, l, first)
    M = [defaultdict(int) for i in range(m)]
    Y = [defaultdict(int) for i in range(m)]
    Z = [{} for j in range(n)]
    for j, w in enumerate(vals):
        for t, x0 in w.items():
            Z[t][j] = x0
    for i, j, v, a1, b1 in I:
        M[i][j] += v
        for var, t, sc in ts:
            coeff = sc * v * (a1 if (P == 6) == (var == 0) else b1)
            if not coeff:
                continue
            shift = t * (3 if P == 6 else 1) % 17
            if first:
                i0, j0 = i - i % 17 + (i + shift) % 17, j
            else:
                i0, j0 = i, j // 289 * 289 + ((j // 17 - shift) % 17) * 17 + j % 17
            for q, x0 in Z[j0].items():
                Y[i0][q] += coeff * x0
    piv = {}
    for r in sorted(range(m), key=lambda i: len(M[i])):
        w = {i: t for i, t in M[r].items() if t}
        rhs = defaultdict(int, Y[r])
        while w:
            i = next((j for j in w if j in piv), None)
            if i is None:
                i = next(j for j, t in w.items() if abs(t) == 1)
                e = w.pop(i)
                piv[i] = (
                    {j: e * t for j, t in w.items()},
                    {j: e * t for j, t in rhs.items() if t},
                )
                break
            e = w.pop(i)
            for j, t in piv[i][0].items():
                h0 = w.get(j, 0) - e * t
                if h0:
                    w[j] = h0
                else:
                    w.pop(j, None)
            for j, t in piv[i][1].items():
                rhs[j] -= e * t
        else:
            assert not any(rhs.values())
    B = [{} for _ in range(n)]
    for i, (w, rhs) in reversed(list(piv.items())):
        h0 = defaultdict(int, rhs)
        for j, t in w.items():
            for q, v in B[j].items():
                h0[q] += v * t
        B[i] = {q: -v for q, v in h0.items() if v}
    K = [{} for j in vals]
    for j, w in enumerate(B):
        for i, v in w.items():
            K[i][j] = v
    for i, w in enumerate(M):
        test0 = defaultdict(int)
        test1 = defaultdict(int, Y[i])
        for j, t in w.items():
            for q, val in Z[j].items():
                test0[q] += t * val
            for q, val in B[j].items():
                test1[q] += t * val
        assert not any(test0.values()) and not any(test1.values())
    print("checked", len(vals), "columns through first order", flush=True)
    return vals, K


def correction(idx, ts, Q):
    F, F1 = lift(idx, ts, Q[idx])
    W, W1 = lift(idx + 1, ts, Q[idx + 1])
    P, R, a, c, h, l = params[idx // 2]
    B = cyclic(P, R, a, c, h)
    N = np.zeros((len(F), len(W), 17), dtype=object)
    for t, ex, k, m in B:
        for z in range(17):
            j = (t * 17 + (-R * ex) % 17) * 17 + z
            v = z * (6 if idx == 0 else 1)
            sc = m * (-1 if v // 17 % 2 else 1)
            for y, w in enumerate(W):
                a0 = w.get(j, 0)
                a1 = W1[y].get(j, 0)
                for var, i, q in ts:
                    if (P == 6) == (var == 0):
                        a1 += (
                            q
                            * ex
                            * w.get(
                                (t * 17 + (-R * ex - i * (3 if P == 6 else 1)) % 17)
                                * 17
                                + z,
                                0,
                            )
                        )
                if not (a0 or a1):
                    continue
                for x, f in enumerate(F):
                    N[x, y, v % 17] += sc * (f.get(k, 0) * a1 + F1[x].get(k, 0) * a0)
    return F, W, N


def calc(ts, Q):
    T = directions[8]
    A = []
    for i in [0, 2]:
        F, W, N = correction(i, ts, Q)
        print("N1", i, abs(N).max(), flush=True)
        V = matrices(i == 0, F, W, T)
        assert all(not any(X) for w in V for _, X in w)
        A.append([[(M, Z.tolist()) for (M, _), Z in zip(w, ns)] for w, ns in zip(V, N)])
    D = combine(*A)
    assert len(D) == 35 and all(len(row) == 17 * 102 for row in D)
    g = 0
    for p in (2, 3):
        R, k = nmod_mat(D, p).rref()
        assert k == 35
        j = 0
        cols = []
        for t in range(k):
            while not R[t, j]:
                j += 1
            cols.append(j)
            j += 1
        d = int(fmpz_mat([[w[j] for j in cols] for w in D]).det())
        g = gcd(g, d)
        print("selector", p, cols, "determinant", d, flush=True)
        assert d % p
    print("gcd", g, flush=True)
    assert g == 1


if __name__ == "__main__":
    supports()
    calc(ts, pre())
