"""Integer-only ordinary counts for the double covers in Sections 14 and 18.

Python 3.10+. The default tests take longer than certificate.py. Run
python3 circle_certificate.py 2 3 4
for selected radii, or use --height 2 1 5/4 3/2. See checks.md for the proof.
"""
from argparse import ArgumentParser
from fractions import Fraction
from math import factorial, isqrt

from certificate import Ball, S, ceildiv, check


class Refine(Exception):
    """An arc needs subdivision."""


def exp_disk(u):
    # Taylor at the *center*, followed by a geometric majorant for the input ball.
    if 2 * u.r >= S:
        raise Refine
    k = 0
    while 8 * u.length() > S * 2**k:
        k += 1
    z = u.center().divint(2**k)
    check(4 * z.upper() <= S, "exponential range reduction failed")
    n = 28
    y = Ball(S)
    for j in range(n, 0, -1):
        y = 1 + (y * z).divint(j)
    y = y.inflate(ceildiv(2 * S, 4**(n+1) * factorial(n+1)))
    for _ in range(k):
        y = y * y
    return y.inflate(ceildiv(y.upper() * u.r, S - u.r))


def root_disk(y):
    # q need not be a rigorous approximation in advance. Verify by y/q^2.
    norm = isqrt(y.a**2 + y.b**2)
    p = isqrt((norm + abs(y.a)) * S // 2)
    if p == 0:
        raise Refine
    small = (y.b * S) // (2 * p)
    q = Ball(p, small) if y.a >= 0 else Ball(small, p)
    q2 = q * q
    if 4 * q2.r >= q2.length():
        raise Refine
    delta = (y * q2.reciprocal() - 1).upper()
    if 2 * delta >= S:
        raise Refine
    # All nonconstant coefficients in the binomial series have modulus <=1/2.
    return q.inflate(ceildiv(q.upper() * delta, 2 * (S - delta)))


def arc_ball(radius, quadrant, i, n):
    # v in [i/n,(i+1)/n], t = radius * i_unit^quadrant * (1+i_unit*v)/(1-i_unit*v).
    # Evaluate the center with integer floors. |dt/dv|_1 < 4 radius.
    a, b = 2 * i + 1, 2 * n
    den = a*a + b*b
    re, im = b*b - a*a, 2*a*b
    if quadrant == 1:
        re, im = -im, re
    p, q = radius.numerator, radius.denominator
    return Ball((S * p * re) // (den*q), (S * p * im) // (den*q),
                2 + ceildiv(2 * S * p, n*q))


def norm_image(t, height=1):
    # The product is even in z and descends holomorphically to the whole t-plane.
    for _ in range(height):
        t = exp_disk(t)
    y = 1 + t
    z = root_disk(y)
    z3 = y * z
    if 2 * max(z.r, z3.r) >= S:
        raise Refine
    u, v = exp_disk(z), exp_disk(z3)
    image = (1 + u + v) * (1 + exp_disk(-z) + exp_disk(-z3))
    if not image.excludes_zero():
        raise Refine
    return image


def winding(boxes):
    # Consecutive 1-norm balls meet. Joining their centers is safe by convexity
    # and the common actual endpoint of the corresponding pair of image arcs.
    total = 0
    for a, b in zip(boxes, boxes[1:] + boxes[:1]):
        check((a.center() - b.center()).length() <= a.r + b.r, "adjacent arcs separated")
        cross = a.a * b.b - a.b * b.a
        if a.b <= 0 < b.b and cross > 0:
            total += 1
        if b.b <= 0 < a.b and cross < 0:
            total -= 1
    return total


def ordinary_count(radius, height=1):
    check(type(height) is int and height in (1, 2, 3), "height must be 1, 2 or 3")
    check(isinstance(radius, (int, Fraction)) and
          0 < radius <= (8, 2, Fraction(1, 2))[height-1],
          "choose a positive radius within the supported range")
    upper = []
    for quadrant in (0, 1):
        work = [(0, 1)]
        while work:
            i, n = work.pop()
            try:
                upper.append(norm_image(arc_ball(radius, quadrant, i, n), height))
            except Refine:
                check(n < 2**60, "unable to certify boundary")
                work.extend([(2*i + 1, 2*n), (2*i, 2*n)])
    lower = [Ball(z.a, -z.b, z.r) for z in reversed(upper)]
    boxes = upper + lower
    count = winding(boxes)
    check(count >= 0, "negative count")
    return count, len(boxes)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--height", type=int, choices=(1, 2, 3), default=1)
    parser.add_argument("radii", type=Fraction, nargs="*")
    args = parser.parse_args()
    defaults = {1: [1, 2, 3], 2: [1], 3: [Fraction(1, 4)]}
    for r in (args.radii or defaults[args.height]):
        total, size = ordinary_count(r, args.height)
        print(f"PASS   h={args.height}   |t| < {r}    {total} zeros with orders"
              f"    {size} boundary arcs", flush=True)
