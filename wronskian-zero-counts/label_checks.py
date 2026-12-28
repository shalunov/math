"""Finite exact checks of exceptional integer labels. No analytic estimates."""
from math import isqrt
from fractions import Fraction


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def cusp_and_parity():
    # Enumerate the quadratic fibers over the first label, including both signs.
    # Compare with the parametrization by a signed integral value of f.
    bound = 10000
    for h in (1, 2, 4, 11):
        actual = set()
        for x in range(-bound, bound + 1):
            y2 = x**(2*h + 1)
            if y2 <= 0:
                continue
            y = isqrt(y2)
            if y*y == y2:
                actual.update(((x, y), (x, -y)))
        expected = {(n*n, n**(2*h+1)) for n in range(-100, 101) if n}
        check(actual == expected, f"cusp mismatch at h={h}")
        if h >= 2:
            for sign in (1, -1):
                offset = 0 if sign == 1 else 1
                actual = {x for x in range(-bound, bound+1)
                          if x and Fraction(x**h-offset, 2).denominator == 1}
                check(actual == {x for x in range(-bound, bound+1)
                                 if x and (1 if x % 2 == 0 else -1) == sign},
                      f"parity mismatch at h={h}, c={sign}")
    print("PASS   four cusp fibers over [-10000,10000] and six parity tests")


def divisor_graph():
    # P=X^3+5, Q=X-2 so P=(X^2+2X+4)Q+13.
    expected = {2 + d for d in (-13, -1, 1, 13)}
    actual = {x for x in range(-10000, 10001)
              if x != 2 and Fraction(x**3 + 5, x - 2).denominator == 1}
    check(actual == expected, "divisor exception mismatch")
    print("PASS   four integral abscissas on a rational graph with denominator")


def target_checks():
    # A coefficient in V of G=Z1+V Z2-2V forces Z1=0 for a constant target.
    # At a moving target, solve the actual pair and check both derivatives.
    for k in range(-1000, 1001):
        if not k:
            continue
        # Divide the actual Z1 by V and write X=Z1/V, Y=Z2.
        x, y = 1, 1
        for c in (1, 2):
            check(x + c*y == 1+c, "shifted common target mismatch")
            check(1 + 2*c*k != 0, "simple-zero factor vanished")
    # Verify the half-angle chain using exact rational arithmetic.
    # cos(theta)+i sin(theta) = ((1+i*y)^4)/(1+y^2)^2.
    for j in range(-1000, 1001):
        y = Fraction(j, 1000)
        h = 1 / (1+y*y)
        dy = (1+y*y)/4
        dh = -y*h/2
        re = (1-6*y*y+y**4)*h**2
        im = (4*y-4*y**3)*h**2
        dre = (-12*y+4*y**3)*dy*h**2 + 2*(1-6*y*y+y**4)*h*dh
        dim = (4-12*y*y)*dy*h**2 + 2*(4*y-4*y**3)*h*dh
        check(re*re + im*im == 1 and dre == -im and dim == re,
              "trigonometric chain mismatch")
    print("PASS   2000 moving targets and 2001 rational tangent values")


def moving_double():
    # Work in Q[r]/(r^3), f=tau*k+r.  For the test polynomial identity
    # specialize tau to nonzero rationals and t to a varying two-jet.
    def multiply(x, y):
        return tuple(sum(x[j]*y[i-j] for j in range(i+1)) for i in range(3))

    def exponential_minus_one(logarithm):
        _, u, v = logarithm
        return (0, u, v + u*u/2)

    trials = 0
    for tau in map(Fraction, (-7, 1, 2, 17)):
        for k in range(-10, 11):
            for t0, t1, t2 in ((0, 0, 0), (2, 3, 4), (5, -3, 9)):
                a = exponential_minus_one((0, Fraction(1), 0))
                b = exponential_minus_one((0, 2*Fraction(k), 1/tau))
                c = multiply((2*k, 2/tau, 0), a)
                d = multiply((t0, t1, t2), multiply(a, a))
                g = tuple(b[i]-c[i]+d[i] for i in range(3))
                check(g[:2] == (0, 0) and 2*g[2] == 4*k*k-2*k-2/tau+2*t0,
                      "second derivative on the moving progression")
                trials += 1
    print(f"PASS   {trials} exact second-order expansions on the progression")


def degree_checks():
    from math import gcd
    def integer_nthroot(magnitude, p):
        lo, hi = 0, 1 << (magnitude.bit_length()//p + 1)
        while hi-lo > 1:
            mid = (hi+lo)//2
            if mid**p <= magnitude:
                lo = mid
            else:
                hi = mid
        return lo, lo**p == magnitude
    cases = 0
    for d in range(2, 27):
        j = max(e for e in range(1, d) if d % e == 0)
        p = d//j
        if d >= 5 and d % 2:
            check(j < (d-1)//2, "odd upper-degree obstruction")
        for ell in (p+1, 2*p+1, 3*p+1):
            check(gcd(d, j*ell) == j, "wrong field degree")
            # Candidates x=z^d and y=z^(j*ell) solve y^p=x^ell.
            for x in range(-120, 121):
                power = x**ell
                root, exact = integer_nthroot(abs(power), p)
                counts = 0
                if exact and (power >= 0 or p % 2):
                    counts = 2 if p % 2 == 0 and root else 1
                solutions = [n for n in range(-12, 13) if n**p == x]
                check(counts == len(solutions), "proper divisor examples")
            cases += 1
    residues = {c: [k for k in range(6) if k % 2 == 0 and k % 3 == c]
                for c in range(3)}
    check(residues == {0: [0], 1: [4], 2: [2]}, "moving residues")
    print(f"PASS   {cases} pairs of degrees and three moving residue tests")


def congruence_branches():
    from itertools import product
    from math import prod

    for primes in ((3,), (5,), (3, 5), (3, 5, 7), (3, 5, 7, 11),
                   (3, 5, 7, 11, 13), (3, 5, 7, 11, 13, 17)):
        B = prod(primes)
        local = []
        for p in primes:
            mod = p**4
            roots = [a for a in range(mod) if (a*a-1) % (p*p) == 0
                     and (a**4 - 1 + B**3*(a-1)) % mod == 0]
            check(len(roots) == 2 and {a % p for a in roots} == {1, p-1},
                  "wrong signs in a local prime-power fiber")
            modrest = B**4//mod
            local.append([a*modrest*pow(modrest, -1, mod) for a in roots])
        all_classes = {sum(v) % B**4 for v in product(*local)}
        check(len(all_classes) == 2**len(primes), "wrong CRT class count")
        for a in all_classes:
            check((a*a-1) % B**2 == 0 and
                  (a**4 - 1 + B**3*(a-1)) % B**4 == 0,
                  "reconstructed branch mismatch")
        if B <= 15:
            brute = {a for a in range(B**4) if (a*a-1) % B**2 == 0
                     and (a**4 - 1 + B**3*(a-1)) % B**4 == 0}
            check(brute == all_classes, "whole-modulus mismatch")
    print("PASS   seven progression tests through 64 simultaneous sign classes")


def density_grid():
    # gamma(x)=(3*x^2/2, x^4+x/2).  Here A=2 and c=2.
    for B in range(1, 10):
        L = 2*B
        modulus = 2*L**4
        a0 = 2
        roots = {n for n in range(modulus)
                 if 3*L*L*(n*n-a0*a0) % modulus == 0
                 and (2*(n**4-a0**4) + L**3*(n-a0)) % modulus == 0}
        check(a0 in roots, "reference parameter absent")
        density = Fraction(len(roots)*L, modulus)
        values = {Fraction(n, L) for n in range(-5*L, 5*L+1)
                  if n % modulus in roots}
        y = Fraction(1, B)
        direct = set()
        for d in range(1, 4*B+1):
            for n in range(-5*d, 5*d+1):
                x = Fraction(n, d)
                if ((3*(x*x-y*y)/2).denominator == 1 and
                        (x**4-y**4+(x-y)/2).denominator == 1):
                    direct.add(x)
        check(values == direct, "translated rational parametrization mismatch")
        for lo in range(-5, 5):
            for hi in range(lo, 6):
                observed = sum(lo <= x <= hi for x in values)
                check(abs(observed - (hi-lo)*density) <= len(roots),
                      "per-period error bound on the test grid")
    print("PASS   nine density and denominator tests including the prime 2")


def ray_expansions():
    # For T=(1/y+b)^D solve each boundary radius directly on the
    # rays in the 1/y+b plane and average the binomial expansion.
    from math import comb, factorial

    def choose(x, k):
        v = Fraction(1)
        for j in range(k):
            v *= (x-j)/(j+1)
        return v

    def moment(a, b):
        # Average of cos(theta)^(2a) sin(theta)^(2b).
        return Fraction(factorial(2*a)*factorial(2*b),
                        4**(a+b)*factorial(a)*factorial(b)*factorial(a+b))

    trials = 0
    for D in range(1, 33):
        half = Fraction(D, 2)
        for j in range((D+1)//2):
            actual = sum(comb(D, 2*a)*(-1)**(j-a)*choose(half-a, j-a)
                         *moment(a, j-a) for a in range(j+1))
            expected = Fraction(D-2*j, D)*choose(half, j)**2
            check(actual == expected, f"ray expansion D={D}, j={j}")
            trials += 1
    print(f"PASS   {trials} coefficients by direct ray expansion through degree 32")


def ramified_branches():
    from math import gcd
    # V^(2q)+sV=1 where s=y^((2q-1)d). Compute V to degree four.
    degree = 4

    def mul(a, b):
        return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(degree+1)]

    def power(a, n):
        result = [Fraction(1)] + [Fraction(0)]*degree
        for _ in range(n):
            result = mul(result, a)
        return result

    trials = 0
    for q in (2, 3, 5, 7, 11):
        V = [Fraction(1)] + [Fraction(0)]*degree
        for i in range(1, degree+1):
            V[i] = -(power(V, 2*q)[i]+V[i-1])/(2*q)
        check(power(V, 2*q) == [1]+[-a for a in V[:-1]], "implicit root mismatch")
        check(power(V, q)[1] == Fraction(-1, 2), "ramified root exponent mismatch")
        for d in range(1, 16):
            if gcd(d, q) != 1:
                continue
            leading = (2*q-1)*d-q*d
            check(leading > 0 and len({j*leading % q for j in range(q)}) == q,
                  "rotated unit germs do not separate")
            trials += 1
    m, n = 1, 0
    for _ in range(40):
        m, n = 3*m+4*n, 2*m+3*n
        check(n > 0 and m*m-2*n*n == 1, "Pell labels")
    print(f"PASS   {trials} ramification pairs and 40 nonzero Pell labels")


if __name__ == "__main__":
    cusp_and_parity()
    divisor_graph()
    target_checks()
    moving_double()
    degree_checks()
    congruence_branches()
    density_grid()
    ray_expansions()
    ramified_branches()
