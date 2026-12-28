# A constant gap and exact equality on a set of lower density at least 5/12

Let $r=\lfloor n^2/4\rfloor+1$, $\theta=\arctan(\sqrt{4r-n^2}/n)$, and $D=\lceil\pi/\theta\rceil-1$. Write $\nu_K(n)$ for the least possible first zero among the algebras of [boundary.md](boundary.md), and put
$$
       t=\begin{cases}2 & n\text{ even},\\ 3 & n\text{ odd},\end{cases}
       \qquad B_t=t\left\lceil\frac{D+1}{t}\right\rceil-1 .
$$

**Theorem.** Uniformly over all infinite fields $K$ the following bounds hold.

1. For all sufficiently large $n$,
$$
                        D\le\nu_K(n)\le D+t .
$$
2. Outside a set of natural density zero,
$$
                        D\le\nu_K(n)\le B_t.
$$
In particular the set of $n$ with $\nu_K(n)=D$ simultaneously over all infinite fields has lower natural density at least $5/12$. In each equality case the generic relation space works. The upper bound in part 2 is also the exact optimum among paired points on a common elliptic embedding over sufficiently large algebraically closed fields, by [elliptic-obstruction.md](elliptic-obstruction.md).

This uses [general-pairs.md](general-pairs.md) and its [characteristic-free proof](general-characteristics.md). No fixed-degree asymptotic is used.

## Rounding in phase

Use the notation $m=n/2$, $a=\sqrt{r-m^2}$, $\tau=m+ia$, $\phi(x)=\arg(x-\bar\tau)$ of [degree-estimate.md](degree-estimate.md) and set
$$
        L=\pi/\theta,\qquad z(x)=\phi(x)/\theta,\qquad \lambda=L/t.
$$
For $n\ge4$ we have $D=\lfloor L\rfloor$ by irrationality. We start at $z(n)=1$. The map $f(x)=n-r/x$ takes $z$ to $z+1$ while $x>0$. The stopping condition $f(x)\le0$ means $z(x)\ge L-2$, since $z(0)=L-1$. If $0<f(x)\le1$ one can instead take the next slope to be $1$ and then stop. In particular throughout a sequence of positive chosen bounds $x_i\ge1$ one has
$$
              z(x_i)\le z(1)=L-1-O(1/n)<L-1 .
$$
Here $L-1-z(1)=(\arctan(a/(m-1))-\theta)/\theta$ is positive and $O(1/n)$.

Only the following intervals are now forbidden:
$$
             (p/q,u/v),\quad uq-pv=1,\quad
                         r\mid p\ \text{or}\ r\mid u
$$
with all entries positive. Their endpoints have numerator gcd with $r$ equal to $1$ or $r$. For a rational strictly inside one of these intervals use the upper endpoint of the largest such interval. The Farey nesting and denominator argument in [degree-estimate.md](degree-estimate.md) proves this is the least admissible bound. Every admissible rational whose numerator gcd is neither $1$ nor $r$ can be approximated arbitrarily closely from above by admissible rationals with numerator gcd $1$ or $r$. Indeed round numbers with numerator $1\bmod r$ approaching from above. Failure of convergence would require an interval of length bounded below beginning at, or containing, the limiting point. There are only finitely many such large intervals locally, and neither possibility is allowed.

At each step with $f(x_i)>1$ round up if forbidden and otherwise keep the value, perturbing admissible values with intermediate gcd as just described by less than $n^{-3}$ in phase. Use this convention also for the initial integer $n$, so $x_1\ge n$ as allowed by the criterion. The inequalities $x_1<r$ and $x_{i+1}<x_i$ are maintained. For perturbations this follows by taking them small enough. For a forbidden interval it follows from its phase width being at most one, as proved below, since a step from its upper endpoint would already reach or pass the lower endpoint. Thus all chosen bounds have gcd $1$ or $r$ and there is no issue about successive intermediate gcds.

## Widths

Set
$$
       j=pu+rqv-nuq .
$$
By [degree-estimate.md](degree-estimate.md), $j\ge0$ and the phase width is $\arctan(a/(m+j))/\theta\le1$. The crucial gain with general points is
$$
              j\equiv0\text{ or }-n\bmod r.
$$
Indeed $r\mid u$ gives the first congruence and $r\mid p$ gives the second by $uq=1+pv$. Thus $j>0$ implies $j\ge r-n$, of order $n^2$.

When $j=0$ we necessarily have $r\mid u$ since $r>n$. As in [density.md](density.md), $|p-q\tau|^2=\gcd(p,r)=1$, $u=rq$, $v=nq-p$. The solutions are $q=1$, $p=m$ if $n$ is even or $p=m\pm1/2$ if $n$ is odd. All do occur. The full intervals in phase are therefore precisely
$$
                 (k\lambda-1,k\lambda),\qquad 1\le k<t.           \tag{1}
$$
They are maximal since every forbidden interval has width at most one.

For the positive $j$, each rounding costs $O(1/n)$ or less. This already implies $O(n)$ steps since there are at most $t-1$ full intervals, each used at most once, and every other step before the cutoff advances by at least $1-O(1/n)$. Hence the procedure terminates. More precisely, on a dyadic range $J\le j<2J$ with $r-n\le J\le n^3$, the number of intervals is
$$
                   O_\eta((1+J/n^2)n^\eta)
$$
for every $\eta>0$. The congruence gives $O(1+J/n^2)$ choices of $j$. For each, $p-q\tau$ divides the positive integer $j(j+n)+r=O(n^6)$ in the Gaussian or Eisenstein integers, using the norm identity in [degree-estimate.md](degree-estimate.md). The divisor bound there is $O_\eta(n^\eta)$. The determinant and dot product then determine $u,v$. Each interval is used at most once and costs at most $n/J$. Summing these ranges, bounding larger $j$ by $n^{-2}$ per step, and adding the perturbations and the possible final cutoff, the total loss **apart from (1)** is
$$
                 O_\varepsilon(n^{-1+\varepsilon})               \tag{2}
$$
for every $\varepsilon>0$. This estimate holds for every sufficiently large $n$.

## Converting to a degree

If $x_s$ is the last chosen slope, then
$$
          s-(t-1)-o(1)\le z(x_s)<L-1 .
$$
Thus the vanishing degree $s+1$ certified by the criterion is at most $D+t$ for all sufficiently large $n$, proving part 1.

For precision in part 2, let $\lambda=b+\gamma$ with $b$ integral and $0<\gamma<1$. Outside a set of density zero,
$$
                       n^{-1/3}<\gamma<1-n^{-1/3}.               \tag{3}
$$
Indeed on each parity class $\lambda=\pi n/(t\sqrt{4r-n^2})+O(1/n)$ with a fixed irrational coefficient, giving equidistribution by irrational rotation. Apply this to fixed shrinking neighborhoods of the endpoints. The loss (2) is $o(n^{-1/3})$.

To account for the final index, continue the phase list with one **unrounded** final step corresponding to $f(x_s)\le0$. It ends at index $s+1$ when phase first reaches $L-1$ or higher. Before that step a raw value in $[z(1),L-1)$ is rounded to $z(1)$. For large $n$ satisfying (3) the first full interval is reached at index $b$, since the raw phase there is $b$ minus at most (2) and the preceding phase is at most $b-1$. Rounding resets the phase to $\lambda-1$. From a reset at $k\lambda-1$ the next reset takes exactly $b+1$ further steps. After $b$ steps phase is at most $(k+1)\lambda-1-\gamma$, and the next raw step gives $(k+1)\lambda-\gamma$ minus at most (2). Full intervals are maximal. After the last reset the same calculation reaches the final threshold $L-1$ in exactly $b+1$ steps. The preceding phase is still below $z(1)$ by (3), so the cutoff causes no earlier change. This gives
$$
                    s+1=b+(t-1)(b+1)=B_t.
$$
Part 2 follows. Finally $B_t=D$ exactly when $\lfloor t\gamma\rfloor=t-1$, of frequency $1/t$ on each parity class. The claimed lower density is therefore $1/4+1/6=5/12$.

## Exact finite checks

The script [general-slopes.py](general-slopes.py) keeps the least admissible bounds and checks the hypothesis on triples separately. Its fast interval walk is as in [slopes.py](slopes.py), using $p+i u\equiv0\bmod r$ instead of the product congruence. As $p,u$ are coprime this has a solution exactly when $u$ is a unit modulo $r$. The option `--slow` performs individual mediant steps instead. Running `python3 general-slopes.py 4 100` gives sharp certificates for
$$
\begin{gathered}
6,\ 10,\ 11,\ 12,\ 13,\ 16,\ 20,\ 21,\ 23,\ 24,\ 30,\ 31,\ 33,\ 34,\ 38,\ 41,\ 44,\ 48,\ 51,\ 52,\\
58,\ 59,\ 61,\ 62,\ 66,\ 69,\ 70,\ 71,\ 72,\ 76,\ 79,\ 80,\ 81,\ 86,\ 89,\ 90,\ 94,\ 98,\ 99,\ 100 .
\end{gathered}
$$
These computations need only the exact rational criterion, independently of the asymptotic estimates. The separate known examples for $n\le6$ are described in [boundary.md](boundary.md). Larger upper bounds for omitted $n$ do not rule out equality for general quadratic relations.
