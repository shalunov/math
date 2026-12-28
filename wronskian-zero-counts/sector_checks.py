"""Integer-ball checks for a fixed-sector count. Python 3.10+, standard library."""
from argparse import ArgumentParser

from certificate import S, Ball, check
from circle_certificate import Refine, arc_ball, exp_disk, winding


def image_ball(z):
    square = z*z
    a, b = exp_disk(square), exp_disk(square + z)
    image = 1+a+z*b
    if not image.excludes_zero():
        raise Refine
    return image


def half_counts(radius):
    check(type(radius) is int and 2 <= radius <= 64, "integer radius from 2 through 64")
    quadrants = []
    for quadrant in (0, 1):
        upper = []
        work = [(0, 1)]
        while work:
            i, n = work.pop()
            try:
                upper.append(image_ball(arc_ball(radius, quadrant, i, n)))
            except Refine:
                check(n < 2**60, "unable to certify the boundary")
                work.extend([(2*i+1, 2*n), (2*i, 2*n)])
        quadrants.append(upper)
    right, left = quadrants

    def reflected(boxes):
        return [Ball(b.a, -b.b, b.r) for b in reversed(boxes)]

    # The imaginary diameter maps into the open right half-plane.
    # Its endpoints are in the bridge ball, so it can be replaced there
    # by two line segments through 1, by a homotopy within that half-plane.
    bridge = Ball(S, 0, S//2)
    rcount = winding(reflected(right)+right+[bridge])
    lcount = winding(left+reflected(left)+[bridge])
    upper = right+left
    check(min(rcount, lcount) >= 0 and
          rcount+lcount == winding(upper+reflected(upper)), "whole-circle check")
    return rcount, lcount, 2*len(upper)


EXPECTED = {
    2: (2, 2, 328),
    4: (6, 6, 1060),
    8: (22, 20, 4140),
    12: (48, 46, 8492),
    16: (86, 82, 16510),
    24: (188, 184, 34106),
    32: (334, 326, 65946),
}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("radii", type=int, nargs="*")
    parser.add_argument("--full", action="store_true", help="check all seven radii")
    args = parser.parse_args()
    for r in (args.radii or (sorted(EXPECTED) if args.full else [2, 4])):
        actual = half_counts(r)
        if r in EXPECTED:
            check(actual == EXPECTED[r], f"unexpected count or subdivision at r={r}")
        right, left, size = actual
        print(f"PASS   r={r}, right {right}, left {left}, {size} circular arcs", flush=True)
