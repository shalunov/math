"""Check transverse points of the moving sixfolds in Sections 9, 11 and 15.

Python 3.10+ standard library. All enclosures and decisions use integers.
A ball (a,b,r) represents |Re z-a/S| + |Im z-b/S| <= r/S.
The vector norm for the final test is the maximum ordinary complex modulus.
See the proof and the interpretation of the center in checks.md.
"""
from dataclasses import dataclass
from math import factorial, isqrt
import json
from pathlib import Path

S = 10**180
R = S // 10**90
CENTERS = (  # Real and imaginary numerators over 10**110
    (-59248456776938625518626498782454801349406386237280392149868999139935948812835913852599037099951941223430247,
     3599894910635067021948985632206355971218730865848511426491621954944267146533913649908955615607006345418300747885),
    (60777064512029758687416348744360325403356392579879111019740729812031178313391631329000564251984161637930204,
     3500068502377039501085592898754019056753986532752651905587291265209058439114743025593487954018588671444607135983),
)


def check(test, reason):
    if not test:
        raise ArithmeticError(reason)


def ceildiv(a, b):
    return -((-a) // b)


@dataclass(frozen=True)
class Ball:
    a: int
    b: int = 0
    r: int = 0

    def __post_init__(self):
        check(all(type(x) is int for x in (self.a, self.b, self.r))
              and self.r >= 0, "invalid ball")

    def center(self):
        return Ball(self.a, self.b)

    def inflate(self, radius):
        return Ball(self.a, self.b, self.r + radius)

    def length(self):
        return abs(self.a) + abs(self.b)

    def upper(self):
        return self.length() + self.r

    def excludes_zero(self):
        return self.length() > self.r

    def __add__(self, other):
        if type(other) is int:
            other = Ball(S * other)
        return Ball(self.a + other.a, self.b + other.b, self.r + other.r)

    __radd__ = __add__

    def __neg__(self):
        return Ball(-self.a, -self.b, self.r)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if type(other) is int:
            return Ball(self.a * other, self.b * other, self.r * abs(other))
        # Integer floors introduce less than two units in the complex 1-norm.
        re = (self.a * other.a - self.b * other.b) // S
        im = (self.a * other.b + self.b * other.a) // S
        e = self.length() * other.r + self.r * other.upper()
        return Ball(re, im, ceildiv(e, S) + 2)

    __rmul__ = __mul__

    def divint(self, n):
        check(type(n) is int and n > 0, "positive integer divisor required")
        return Ball(self.a // n, self.b // n, ceildiv(self.r, n) + 2)

    def __pow__(self, n):
        check(type(n) is int and n >= 0, "negative exponent")
        result = Ball(S)
        for _ in range(n):
            result = result * self
        return result

    def reciprocal(self):
        # With q an approximate inverse, the geometric series gives
        # ||1/z - q|| <= ||q|| ||1-qz|| / (1-||1-qz||).
        den = self.a**2 + self.b**2
        check(den > 0, "zero center in reciprocal")
        q = Ball((self.a * S**2) // den, (-self.b * S**2) // den)
        error = (1 - q * self).upper()
        check(error < S, "reciprocal bound failed")
        return q.inflate(ceildiv(q.upper() * error, S - error))

    def exp(self):
        k = 0
        while 8 * self.upper() > S * 2**k:
            k += 1
        z = self.divint(2**k)
        check(4 * z.upper() <= S, "exponential range reduction failed")
        n = 110
        y = Ball(S)
        for j in range(n, 0, -1):
            y = 1 + (y * z).divint(j)
        y = y.inflate(ceildiv(2 * S, 4**(n+1) * factorial(n+1)))
        for _ in range(k):
            y = y * y
        return y


HALF = Ball(S // 2)


def phase_x(v):
    # log((v+1/2)/(v-1/2)) = 2 sum z**(2j+1)/(2j+1), z=1/(2v).
    z = (2 * v).reciprocal()
    check(4 * z.upper() <= S, "logarithm range failed")
    n = 160
    q = z * z
    y = Ball(0)
    for j in reversed(range(n)):
        y = Ball(S).divint(2*j + 1) + q * y
    return (2 * z * y).inflate(ceildiv(3 * S, 4**(2*n+1)))


def alpha_ball():
    a = 2 * S**16
    for _ in range(4):
        a = isqrt(a)
    check(a**16 <= 2 * S**16 < (a + 1)**16, "wrong sixteenth root")
    return Ball(a, 0, 1)


def corner_matrices():
    # theta^2 = 2 + sqrt(2). Compute the inner floor exactly.
    target = 2*S**2 + isqrt(2*S**4)
    t = isqrt(target)
    check(t*t <= target < (t+1)**2, "quartic root bracket")
    theta = Ball(t, 0, 1)
    conjugate = theta**3 - 3 * theta
    lo, hi = S, 2*S
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**5 <= 2*S**5:
            lo = mid
        else:
            hi = mid
    check(lo**5 <= 2*S**5 < (lo+1)**5, "fifth root bracket")
    beta = Ball(lo, 0, 1)
    A = [[theta**i, conjugate**i] for i in range(4)]
    B = [[int(i == 2) + a*beta + b*beta**2,
          int(i == 3) - a*beta**2 + b*beta] for i, (a, b) in enumerate(A)]
    return A, B


def residual_and_jacobian(v, case=9):
    x = [phase_x(t) for t in v]
    y1 = [(t - HALF).reciprocal() for t in v]  # y_j minus one
    xp = [-(t + HALF).reciprocal() * y1[j] for j, t in enumerate(v)]
    if case == 15:
        A, B = corner_matrices()
        D = ((1, 2), (2, 1))
        f = x[0]**2 + x[1]**2
        g = [f*v[k] + sum(D[k][j]*x[j]**5 for j in range(2))
             for k in range(2)]
        gp = [[int(k == j)*f + (2*x[j]*v[k] + 5*D[k][j]*x[j]**4)*xp[j]
               for j in range(2)] for k in range(2)]
        u = [sum(A[i][k]*v[k] + B[i][k]*g[k] for k in range(2))
             for i in range(4)]
        up = [[A[i][j] + sum(B[i][k]*gp[k][j] for k in range(2))
               for j in range(2)] for i in range(4)]
    elif case == 11:
        a, b = v
        ua, ub = x[0]**4, x[1]**4
        du, dv = [4 * x[j]**3 * xp[j] for j in range(2)]
        u = [a**3 + ub, a**2 * b + b + ua,
             a * b**2 + a + ub, b**3 + 2 * ua]
        up = [[3 * a**2, dv], [2 * a * b + du, a**2 + 1],
              [b**2 + 1, 2 * a * b + dv], [2 * du, 3 * b**2]]
    else:
        check(case == 9, "unexpected system")
        a = alpha_ball()
        t = [v[j]**3 + x[j]**4 for j in range(2)]
        tp = [3 * v[j]**2 + 4 * x[j]**3 * xp[j] for j in range(2)]
        A = [[a**i, a**(4*i)] for i in range(4)]
        u = [sum(A[i][j] * t[j] for j in range(2)) +
             (v[i-2] if i >= 2 else 0) for i in range(4)]
        up = [[A[i][j] * tp[j] + int(i == j + 2) for j in range(2)]
              for i in range(4)]
    Z = [q.exp() for q in u]
    rows = ((-1, -2, 1, 0), (-2, -5, 0, 1))
    F, J = [], []
    for i, row in enumerate(rows):
        z = Z[0]**(i+1) * Z[1]
        F.append(sum(row[k] * Z[k] for k in range(4))
                 + (2, 6)[i] - y1[i] * z)
        # (y_i - 1)' = -1/(v_i - 1/2)**2. Apply the product rule.
        J.append([
            sum(row[k] * Z[k] * up[k][j] for k in range(4))
            + int(i == j) * y1[i]**2 * z
            - y1[i] * z * ((i + 1) * up[0][j] + up[1][j])
            for j in range(2)])
    return F, J, x, u, Z


def certify(pairs=CENTERS, case=9):
    centers = [Ball(a * (S // 10**110), b * (S // 10**110))
               for a, b in pairs]
    f, j, *_ = residual_and_jacobian(centers, case)
    inv = (j[0][0] * j[1][1] - j[0][1] * j[1][0]).reciprocal()
    # Use one fixed rational matrix, taking centers after multiplication.
    C = [[(entry * inv).center() for entry in row]
         for row in ((j[1][1], -j[0][1]), (-j[1][0], j[0][0]))]
    h = max(sum(row[t] * f[t] for t in range(2)).upper() for row in C)
    # The complex polydisc of radius R/S is contained in these 1-norm balls.
    _, J, x, u, Z = residual_and_jacobian([v.inflate(2 * R) for v in centers], case)
    norm = max(sum((int(i == k) - sum(C[i][t] * J[t][k]
                                        for t in range(2))).upper()
                   for k in range(2)) for i in range(2))
    check(10**100 * h < S, "Newton displacement too large")
    check(10**55 * norm < S, "Jacobian variation too large")
    check(h * S + norm * R < R * S, "not a contraction into the polydisc")
    check(all(z.excludes_zero() for z in (Z[0]-1, Z[1]-1, Z[0]-Z[1], u[0]+u[1])),
          "specified algebraic exclusion could vanish")
    check(all(100 * q.upper() < 3 * S for q in x), "outside the stated x range")
    check(all(abs(q.b) - q.r > 75000 * S for q in u), "phase too small")
    if case == 15:
        check(all(20000 * q.upper() < S for q in x), "not in small x chart")
    y = [1 + (v.inflate(2 * R) - HALF).reciprocal() for v in centers]
    return h, norm, [Ball(S), *x, *u, *y, *Z]


def nonsingular(matrix):
    # Complex interval elimination. Every possible matrix in the input boxes
    # follows these row operations, with nonzero pivots, on the same path.
    n = len(matrix)
    check(all(len(row) == n for row in matrix), "matrix must be square")
    a = [row[:] for row in matrix]
    for j in range(n):
        p = max(range(j, n), key=lambda i: a[i][j].length() - a[i][j].r)
        a[j], a[p] = a[p], a[j]
        check(a[j][j].excludes_zero(), f"pivot {j + 1} could vanish")
        inverse = a[j][j].reciprocal()
        for i in range(j + 1, n):
            multiplier = a[i][j] * inverse
            for k in range(j + 1, n):
                a[i][k] = a[i][k] - multiplier * a[j][k]


if __name__ == "__main__":
    certify()
    print("PASS   Section 9, certified one transverse point")
    for case, stem in [(11, "rational"), (15, "corner")]:
        path = Path(__file__).with_name(stem + "-centers.json")
        data = json.loads(path.read_text(encoding="utf-8"))
        check(len(data) == 13, "expected 13 centers")
        matrix = []
        for entry in data:
            pairs = [(int(re), int(im)) for re, im in entry]
            check(len(pairs) == 2, "expected two variables")
            _, _, row = certify(pairs, case)
            matrix.append(row)
        print(f"PASS   Section {case}, certified 13 transverse points")
        nonsingular(matrix)
        print("PASS   13 by 13 paired affine evaluation matrix is invertible")
    print("PASS   unique root per complex polydisc of radius 10^-90")
    print("PASS   Newton displacement < 10^-100, derivative norm < 10^-55")
    print("PASS   paired exclusion avoided, |x_j| < 0.03, |Im u_i| > 75000")
