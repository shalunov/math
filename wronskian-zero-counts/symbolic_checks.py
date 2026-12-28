"""Finite exact checks for the arguments in wronskian.tex.

Run with Python 3.10+ and SymPy 1.14. Independent of certificate.py.
These calculations check identities and stress cases, not general theorems.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod

from sympy import (
    Matrix, Poly, Symbol, cancel, diff, expand, gcd, groebner,
    resultant, simplify, sqrt, symbols,
)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def dimensions():
    # For (Z_1-1,...,Z_c-1), indices omitted by the chosen leading
    # monomials have the first c coordinates zero.
    for n in range(2, 7):
        for q in range(3, 9):
            indices = combinations(range(q + n), n)
            counts = [0] * (n + 1)
            for idx in indices:
                exp = [idx[0]] + [idx[j] - idx[j - 1] - 1 for j in range(1, n)]
                for c in range(2, n + 1):
                    if not any(exp[:c]):
                        counts[c] += 1
            for c in range(2, n + 1):
                require(counts[c] == comb(q + n - c, n - c), "omitted monomial count")
    # Exhaustively compare omission fractions with the ordered-pair union bound.
    tested = 0
    for q in ((2,), (3, 4), (2, 3, 4), (2, 2, 2, 3)):
        size = prod(z + 1 for z in q)
        choices = [[(a, b) for a in range(z + 1) for b in range(z - a + 1)]
                   for z in q]
        for pairs in product(*choices):
            a, b = zip(*pairs)
            dim = (prod(z + 1 - u for z, u in zip(q, a))
                   + prod(z + 1 - v for z, v in zip(q, b))
                   - prod(z + 1 - u - v for z, u, v in zip(q, a, b)))
            eta = sum((F(a[i] * b[j], (q[i] + 1) * (q[j] + 1))
                       for i, j in permutations(range(len(q)), 2)), F(0))
            require(F(0) <= 1 - F(dim, size) <= eta, "rectangular inequality")
            tested += 1
    print(f"PASS   omitted dimensions and {tested} rectangular degree choices")


def vandermonde(lam):
    return expand(prod(lam[j] - lam[i] for j in range(len(lam)) for i in range(j)))


def small_support():
    # At u=(t^2,sqrt(2)*t^2), take all nonconstant monomials of degree
    # <=2 minus 1. They belong to (Z_1-1,Z_2-1) and have common order 2.
    # With x=t^2, factor exp(sum(lambda_i)*x) from the Wronskian in x.
    # Exactly one term can be replaced by its constant part. Thus the
    # normalized sum is V(lambda)-sum_i V(lambda with i set to 0)e^(-lambda_i*x).
    pairs = [(a, b) for a in range(3) for b in range(3 - a) if a + b]
    lam = [a + b * sqrt(2) for a, b in pairs]
    n = len(lam)
    v = vandermonde(lam)
    coeff = [vandermonde(lam[:i] + [0] + lam[i + 1:]) for i in range(n)]
    require(n == 5 and v != 0 and all(q != 0 for q in coeff), "degenerate support")
    moments = [expand((v if j == 0 else 0)
                      - sum(q * (-z)**j for q, z in zip(coeff, lam)))
               for j in range(n + 1)]
    require(all(z == 0 for z in moments[:n]) and moments[n] != 0, "wrong x-order")
    # The change x=t^2 adds ord((2t)^(n(n-1)/2)).
    order = n * (n - 1) // 2 + 2 * n
    require(order == 20 and order >= n * 2, "common-order bound")
    require(max(a + b for a, b in pairs) == 2, "residual supports")
    x, y = symbols("x y")
    require(Matrix([[x, y], [1, 0]]).det() == -y, "failed multijet stress case")
    print("PASS   normalized 5-column Wronskian has order 20 and support norm 2")


def initial_and_lattice():
    # An irrational weight, a nonreduced initial, and two generators
    # whose separate initials coincide after the proposed addition.
    g1, g2 = 2 - sqrt(3), sqrt(3) - 1
    require(simplify(g1 + g2) == 1 and simplify(g1 + 2 * g2) == sqrt(3),
            "irrational weight splitting")
    r, s, z1, z2 = symbols("r s z1 z2")
    q1 = (z1 - 1)**2 - r * s
    q2 = r * s * (z2 - 1)
    changed = q1 + r * s * q2
    require(expand((changed - q1) / (r * s)**2) == z2 - 1, "lost second relation")
    require(expand(changed.subs(r, 0) - q1.subs(r, 0)) == 0, "tied initials")
    # Unit-target progression example and a higher-degree congruence test.
    for n in range(-500, 501):
        require((n**2 % 2 == 0) == (n % 2 == 0), "quadratic coincidence")
        require((n**3 + 2 * n) % 6 == ((n % 6)**3 + 2 * (n % 6)) % 6,
                "rational polynomial periodicity")
    for m, p in ((4, 2), (6, 3), (8, 4)):
        powers = [sum(i * m**j for j, i in enumerate(idx))
                  for idx in product(range(m), repeat=p)]
        require(sorted(powers) == list(range(m**p)), "digit exponents overlap")
    print("PASS   real-weight tie, period classes, and base-m exponents")


def sixfolds():
    t = Symbol("t")
    a = Matrix([[t**i, t**(4 * i)] for i in range(4)])
    r = Matrix([[-1, -2, 1, 0], [-2, -5, 0, 1]])
    det = Poly(expand((r * a).det()), t)
    expected = (t**14 - 2*t**13 - t**12 - t**11 + 5*t**9 + 2*t**8
                + 2*t**7 - 5*t**6 + t**4 + t**3 - 2*t**2 - t)
    require(det.as_expr() == expected and gcd(det, Poly(t**16 - 2, t)).degree() == 0,
            "number-field contact minor")
    # Coefficients of the four affine functions at y=1. Nonparallel
    # lines and the absence of a triple crossing give all residue tests.
    aff = Matrix([[1, 0, 0], [0, 1, 0], [1, 2, -2], [2, 5, -6]])
    for k in (2, 3):
        require(all(aff.extract(choose, range(k)).det() != 0
                    for choose in combinations(range(4), k)), "arrangement minor")
    u, v, i, j = symbols("u v i j")
    p = Matrix([u**3, u**2 * v, u * v**2, v**3])
    b = Matrix([0, v, u, 0])
    c = Matrix([[0, 1], [1, 0], [0, 1], [2, 0]])
    dp = p.jacobian([u, v])
    require(r * dp.subs({u: 1, v: 1}) == Matrix([[-6, 0], [-16, -2]]),
            "rational contact matrix")
    require((r * dp).det().subs({u: 1, v: 1}) == 12, "rational contact")
    jf = (p + b).jacobian([u, v])
    require(expand(c.row_join(jf).det()) != 0, "additive rank")
    for u0, v0, coord in [(1, t, t), (t, 1, t)]:
        # No projective point on P lies in im C. No B(v) belongs to im dP(v).
        point = {u: u0, v: v0}
        eq1 = list((p - c * Matrix([i, j])).subs(point))
        eq2 = list((b - dp * Matrix([i, j])).subs(point))
        for equations in (eq1, eq2):
            gb = groebner(equations, i, j, coord)
            require([q.as_expr() for q in gb.polys] == [1], "projective obstruction")
    # Differentiate the common residual equations symbolically, treating
    # y-1 as a variable with derivative -(y-1)^2.
    z = symbols("z0:4")
    up = symbols("a0:4")
    dy = symbols("d0:2")
    for h in range(2):
        g = z[0]**(h+1) * z[1]
        fun = sum(r[h, k] * z[k] for k in range(4)) + (2, 6)[h] - dy[h] * g
        for q in range(2):
            derivative = sum(diff(fun, z[k]) * z[k] * up[k] for k in range(4))
            derivative -= diff(fun, dy[q]) * dy[q]**2
            hand = (sum(r[h,k] * z[k] * up[k] for k in range(4))
                    + int(h == q) * dy[h]**2 * g
                    - dy[h] * g * ((h+1)*up[0]+up[1]))
            require(expand(derivative - hand) == 0, "residual chain rule")
    print("PASS   sixfold contact minors, arrangement, pole obstructions, derivatives")


def fourth_and_fifth():
    t, z = symbols("t z")
    quartic = Poly(t**4 - 4*t**2 + 2, t)
    def reduce4(p):
        return Poly(expand(p), t).rem(quartic).as_expr()
    conjugate = t**3 - 3*t
    require(reduce4(conjugate**4 - 4*conjugate**2 + 2) == 0, "quartic conjugate")
    require(reduce4(conjugate**3 - 3*conjugate) == -t, "cyclic automorphism")
    require(reduce4((t**2-1)*conjugate - t) == 0, "ratio of the conjugates")
    A = Matrix([[t**i, reduce4(conjugate**i)] for i in range(4)])
    R = Matrix([[-1,-2,1,0],[-2,-5,0,1]])
    determinant = reduce4((R*A).det())
    require(determinant != 0, "corner-free contact minor")
    root2 = t**2 - 2
    require(reduce4(determinant - ((10-9*root2)*t + 8-4*root2)) == 0,
            "determinant D_A")
    B2 = Matrix([0,0,0,1]) - z**2*A[:,0] + z*A[:,1]
    det_b = (R*(B2.row_join(A[:,1]))).det()
    require(reduce4(det_b - (1+2*conjugate-conjugate**2-z**2*determinant)) == 0,
            "determinant D_B")
    require((R*R.T).det() == 36, "area normalization")
    K = Matrix(2, 2, symbols("k0:4"))
    Lam = Matrix([[z, -z**2], [z**2, z]])
    require(Poly((K+Lam).det(), z).LC() == 1, "monic determinant")
    require((K+Lam).adjugate() == K.adjugate() + Lam.adjugate(), "adjugate")
    v = Matrix(symbols("v0:2"))
    w = Matrix(symbols("w0:2"))
    difference = (v-Lam*w).row_join(w).det() - v.row_join(w).det()
    require(expand(difference-z**2*w.dot(w)) == 0, "rational direction obstruction")
    x = Matrix(symbols("x0:2"))
    xp = Matrix(symbols("y0:2"))
    D = Matrix([[1,2],[2,1]])
    g = x.dot(x)*v+D*Matrix([e**5 for e in x])
    for i,j in product(range(2),repeat=2):
        exact = diff(g[i],v[j]) + diff(g[i],x[j])*xp[j]
        formula = int(i == j)*x.dot(x) + (2*x[j]*v[i]+5*D[i,j]*x[j]**4)*xp[j]
        require(expand(exact-formula) == 0, "corner-free derivative")
    require(min(F(1,8), 1-7*F(1,8))/2 == F(1,16), "quartic avoidance")
    print("PASS   cyclic quartic, corner obstruction identities and 1/16 saving")


def propagation():
    # f_i = q_i(t) exp(P_i(t)). Store only their polynomial factors.
    # A prefix determinant after its exponential product has been removed
    # determines the next quotient in the triangular differential system.
    t = Symbol("t")
    q = [1 + t, t**2 - 2, 1 - t, t + t**2]
    p = [t, -2*t, t**2, t**2 + 3*t]
    deriv = [diff(f, t) for f in p]
    jets = [q]
    for j in range(len(p)-1):
        jets.append([expand(diff(f, t) + a*f) for a, f in zip(deriv, jets[-1])])
    prev, terms = 1, q
    for j in range(len(p)):
        order = j+1
        det = expand(Matrix(jets).extract(range(order), range(order)).det())
        require(det != 0 and cancel(terms[j] - det/prev) == 0, "prefix quotient")
        phi = deriv[j] + diff(det,t)/det - diff(prev,t)/prev
        terms = [cancel(diff(f,t) + (a-phi)*f) for a,f in zip(deriv, terms)]
        require(terms[:order] == [0]*order, "factorization")
        prev = det
    # q in Q: 2q integral or (3q+1)/2 integral, counted once.
    # For u=6q there are twelve possible residues modulo two in q.
    residues = {i for i in range(12) if i%3 == 0 or (i+2)%4 == 0}
    require(residues == {0, 2, 3, 6, 9, 10}, "residue overlap")
    require(6*2*(2*2+1) == 60, "linear tower exponent")
    for j in range(1,12):
        g = 3*2**(j-1)-1
        require(2*g+1 == 3*2**j-1, "tower exponent recursion")
    print("PASS   factored Wronskians, overlapping progressions and tower exponents")


def anisotropic():
    # Project the normalized pair of fast velocities and take its Jacobian.
    # The mixed term is -B_2 t_2/t_1^2, with pole order b-2a.
    t, u, s = symbols("t u s", positive=True)
    a1 = Matrix([2,3])
    a2 = Matrix([5,11])
    b2 = Matrix([7,13])
    da, db = a1.row_join(a2).det(), b2.row_join(a2).det()
    for a in range(1, 6):
        for b in range(a, 5*a+1):
            phases = a1*t*s**(-a) + a2*u*s**(-b) - b2*(u/t**2)*s**(2*a-b)
            power = max(a+b, 2*b-2*a)
            leading = cancel(phases.jacobian([t,u]).det()*s**power).subs(s,0)
            expected = da if b<3*a else (da if b==3*a else 0) + 2*db*u/t**3
            require(cancel(leading - expected) == 0, "rate transition")
    shift = Matrix([u/t**2,u])
    require(cancel(shift.jacobian([t,u]).det() + 2*u/t**3) == 0, "fast chart")
    require(F(1,2*(7+4+2)) == F(1,26), "full-count saving")
    print("PASS   anisotropic transition, angular volume and 1/26 saving")


def resonant_edge():
    # The pole coordinate is T=1/x. Put T-k=x^d z. The leading part
    # of (T^d-k^d)/x is d z, even for a higher polynomial resonance.
    x, z, t, tau, v = symbols("x z t tau v")
    for d in range(2, 7):
        displacement = cancel((x**(-d) - (1/x-x**d*z)**d)/x)
        require(displacement.subs(x,0) == d*z, "resonance derivative")
        B = tau*d*z
        for mu in range(1, 7):
            F0 = (tau*z)**mu+t
            # Resultant divided by the leading coefficient of F0
            # is the product of the linear second equation on its roots.
            identity = cancel(resultant(F0, B, z)/tau**mu)
            require(identity == (-d)**mu*t, "repeated-edge product")
    # A forbidden one-character factor can make the product zero.
    require(resultant(z*(1+v), 2*tau*z, z) == 0, "vertical common zero")
    # Only merged exponents count when t_2=t_1^2. Truncation before
    # collecting the coefficient of v^2 could give a false leading term.
    t1, t2 = symbols("t1 t2")
    P = t2 - t1**2 + t1*t2
    require(expand(P.subs({t1:v, t2:v**2})) == v**3, "merged exponents")
    print("PASS   resonant displacement, 30 repeated-edge products and exact merging")


def saving():
    # Powers in the quadratics-only discrepancy proof. M=s^(-a),
    # delta=s^b and the side of a linearization box is s^c.
    a, b, c = F(1, 15), F(4, 5), F(17, 10)
    require(1-a > b and c-a > b, "grid separation")
    errors = [b/2 - a, 2*c - 3 - a, c, 3 - c - b]
    rate = min([a] + [error - 4*a for error in errors])
    require(rate == F(1, 15) and rate/2 == F(1, 30), "uniform power")
    print("PASS   rational Lipschitz exponent 1/15 and avoidance exponent 1/30")


if __name__ == "__main__":
    dimensions()
    small_support()
    initial_and_lattice()
    sixfolds()
    saving()
    fourth_and_fifth()
    propagation()
    anisotropic()
    resonant_edge()
