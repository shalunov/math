"""Integral degree-13 comparison on seven generators. Python 3 and python-flint.
See seven-uniform.md. Matrices are written in coefficient coordinates on
both finite schemes. Inputs are literal integer arrays, with no random choices.
"""

from collections import defaultdict
from math import gcd
from flint import fmpz_mat


def CYC(k, a, h):
    # input component, power, basis vector, coefficient
    out = []
    ptr = k
    for i in range(k):
        den = (
            ((i + 1) * a + k - 1) // k - (i * a + k - 1) // k
            if k == 3
            else ((i + 1) * a) // k - (i * a) // k
        )
        out.append((i, 0, i, 1))
        out.append((i, den, (i - 1) % k, (h if not i else 1)))
        for t in range(1, den):
            out.append((i, t, ptr, 1))
            ptr += 1
    assert ptr == a
    return out


def res(P, Q, a, c, h, l, sign=1):
    # Output chart Y, input chart X=Y^(-sign*Q) in local order.
    # left p=4,q=3, Y=X^4, X=Y^-3. right P=3,Q=4, X=Y^-3, Y=X^4, sign=-1
    r = P * Q + 1
    M = [[0] * (Q * c * r) for j in range(a * (Q * Q - 1))]
    B = CYC(c, a, h)

    def put(i, j, b, z):
        for t, ex, k, m in B:
            row = (i * (Q - 1) + max(0, i - 1) + b) * a + k
            col = (j * c + t) * r + (z + sign * Q * ex) % r
            M[row][col] += m

    for j in range(Q):
        d = r - Q + (j == 0)
        for k in range(d + 1, r):
            put(j, j, k - d - 1, k)
        # l*top +G*constant =0
        for t, ex, k, m in B:
            row = (j * (Q - 1) + max(0, j - 1) + r - 1 - d) * a + k
            M[row][(j * c + t) * r + (d + sign * Q * ex) % r] += l * m
            M[row][(((j - 1) % Q) * c + t) * r + (sign * Q * ex) % r] += m * (
                (-1) ** Q if not j else 1
            )
    return M, B


def evaluate(P, Q, a, c, h, l, sign=1):
    r = P * Q + 1
    # solve sections in label coordinate g=u or v. g^r=(-1)^P
    A = [[0] * (a * Q * r) for i in range(c * r * r)]
    for t, ex, k, m in CYC(c, a, h):
        for j in range(Q + 1):
            for v in range(r):
                z = (j - sign * Q * ex) % r
                w = v - (j == Q)
                row = (t * r + z) * r + w % r
                col = ((j % Q) * a + k) * r + v
                A[row][col] += m * (l if j == Q else 1) * ((-1) ** P if w < 0 else 1)
    return A


def intker(A):
    M = fmpz_mat(A)
    R, Q, k = M.rref()
    assert k == len(A), (len(A), k)
    piv = []
    i = 0
    for t in range(k):
        while R[t, i] == 0:
            i += 1
        piv.append(i)
        i += 1
    lead = fmpz_mat([[s[j] for j in piv] for s in A])
    det = int(lead.det())
    free = [j for j in range(len(A[0])) if j not in set(piv)]
    W = []
    for j in free:
        v = [0] * len(A[0])
        v[j] = int(Q)
        for t, i in enumerate(piv):
            v[i] = -int(R[t, j])
        g = gcd(*v)
        W.append([x // g for x in v])
    assert abs(det) == 1 and (M * fmpz_mat(W).transpose()).is_zero()
    print("matrix", k, "x", len(A[0]), "pivot determinant", det, "nullity", len(W))
    return W, det


def kernels(l, c, d):
    out = []
    for P, Q, a, k, h, s in [(4, 3, 23, 5, c, 1), (3, 4, 10, 3, d, -1)]:
        M, B = res(P, Q, a, k, h, l, s)
        A = evaluate(P, Q, a, k, h, l, s)
        W, dm = intker(M)
        V, da = intker(A)
        out.append((W, V, dm, da))
    return out


def omega(P, Q, s):
    # P actual left entry in local order, Q right. Variable H0 coordinate for varied site.
    # marks at local X=z, Y=z^(sign *P); right X=Y(original), Y=X(original)=X^(-3) local z.
    # label coordinate g=u first if s=+, second if s=-. Convert all to u.
    # S: X, Y, u exponents and coefficient. K: two row indices, X exponent, coefficient.
    # opp: row index, X exponent, u exponent, coefficient. Here Y=X^4 globally.
    S = [(j, 0, (-3 * j) % 13, 1) for j in range(4)] + [(4, 0, 1, 1)]
    S = S + [(j, 3, a + 3, -b) for j, k, a, b in S]
    S += [(j, k, k + (j == 4), (-1) ** k) for k in range(1, 3) for j in (0, 4)]
    K = [(j, 0, -4 * (1 + j), (-1) ** j) for j in range(3)]
    K += [(0, k, k - 4, (-1) ** k) for k in range(1, 4)]
    opp = [(j, 0, -3 * j, (-1) ** j) for j in range(4)] + [(0, 4, 1, 1)]
    if s < 0:
        S = [(k, j, a, b) for j, k, a, b in S]
        K = [(k, j, z, b) for j, k, z, b in K]
        opp = [(j, 0, -j, 1) for j in range(3)] + [(0, 1, -3, -1)]
    return S, K, opp


def matrices(P, Q, a, c, h, l, s, T, W, V):
    r = P * Q + 1
    S, K, opp = omega(P, Q, s)
    # D[j,b,t] extracts [1] in global X after inserting X^t.
    D = defaultdict(lambda: defaultdict(int))
    for j, j0, z0, b0 in K:
        for j1, z1, a1, b1 in opp:
            if j0 != j1:
                continue
            for i, w, e, b2 in S:
                for inp in range(Q + 1):
                    if inp + i >= 7:
                        continue
                    for out in range(8):
                        val = T[out % 7][inp + i] * (l if out == 7 else 1)
                        if not val:
                            continue
                        t = (
                            -z0
                            - z1
                            - (4 if s == 1 else 1) * w
                            - (1 if s == 1 else 4) * out
                        ) % r
                        D[j, inp, t][(a1 + e) % r] += val * b0 * b1 * b2
    B = CYC(c, a, h)
    rows = []
    for row in W:
        A = defaultdict(int)
        for t, ex, k, m in B:
            for j in range(Q):
                for b in range(r):
                    v = row[(j * c + t) * r + b]
                    if v:
                        A[k, j, (b - s * Q * ex) % r] += m * v
        by = defaultdict(list)
        for (k, j, b), v in A.items():
            if v:
                by[k].append((j, b, v))
        rows.append(by)
    out = []
    for V0 in V:
        phi = []
        for i, v0 in enumerate(V0):
            if not v0:
                continue
            b = i // (a * r)
            k = i // r % a
            z = i % r

            def term(b, k, z, v):
                if s == 1:
                    return b, k, z % r, v
                return b, k, (3 * z) % r, v * (-1 if z % 2 else 1)

            phi.append(term(b, k, z, v0))
            if b == 0:
                phi.append(term(Q, k, z - 1, v0 * l))
        cols = []
        for row in rows:
            M, N = [0] * r, [0] * r
            for b, k, z, v in phi:
                for j, t, h0 in row[k]:
                    if b == j == t == 0:
                        N[z] += v * h0
                    for w, m0 in D[j, b, (t * (1 if s == 1 else 4)) % r].items():
                        M[(z + w) % r] += v * h0 * m0
            cols.append((M, N))
        out.append(cols)
    return out


def combine(L, R):
    return [
        [
            sum(a[i] * d[-i] + b[i] * c[-i] for i in range(13))
            for a, b in x
            for c, d in y
        ]
        for x in L
        for y in R
    ]


variations = [
    [
        [0, 0, -1, 0, 1, 0, 0],
        [0, 0, 0, 1, -1, 1, -1],
        [0, -1, -1, 1, 0, 1, 1],
        [1, -1, 0, -1, 1, -1, 1],
        [0, 0, 1, -1, 0, 0, 0],
        [1, 1, -1, 1, 0, 0, 1],
        [0, -1, 1, -1, -1, 1, 0],
    ],
    [
        [-1, 1, -1, 0, -1, 0, 0],
        [0, 1, 0, -1, -1, 0, -1],
        [0, 0, 1, -1, 1, 0, 0],
        [1, -1, 1, -1, 0, -1, -1],
        [-1, 1, 1, -1, 0, 1, -1],
        [0, 1, -1, 1, -1, 0, 0],
        [1, -1, 0, -1, 1, -1, 0],
    ],
    [
        [-1, -1, -1, 0, -1, 1, 1],
        [0, 0, 1, -1, 1, -1, 1],
        [1, -1, 0, 1, 0, 1, 1],
        [0, 1, 0, 1, 0, -1, -1],
        [0, 0, 0, 0, 0, 1, -1],
        [1, -1, -1, -1, -1, -1, 0],
        [-1, -1, 1, 1, 0, 1, 1],
    ],
]


def check():
    (W, V, _, _), (X, Y, _, _) = kernels(1, 1, 0)
    assert (len(W), len(V), len(X), len(Y)) == (11, 52, 6, 13)
    common = 0
    for T in variations:
        L = matrices(4, 3, 23, 5, 1, 1, 1, T, W, V)
        R = matrices(3, 4, 10, 3, 0, 1, -1, T, X, Y[:1])
        D = combine(L, R)
        det = int(fmpz_mat([row[:52] for row in D]).det())
        common = gcd(common, det)
        print("order", len(D), "determinant", det, "running gcd", common)
    assert common == 1


if __name__ == "__main__":
    check()
