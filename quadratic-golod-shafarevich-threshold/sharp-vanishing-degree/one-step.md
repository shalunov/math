# Within one degree over every infinite field

Let $D$ be the universal [first nonpositive coefficient index](boundary.md), $r=\lfloor n^2/4\rfloor+1$ and $\nu_K(n)$ the least possible first vanishing degree for $n$ generators and precisely $r$ independent quadratic relations.

**Theorem.** For every infinite field $K$ one has
$$
                      D\le \nu_K(n)\le D+1
$$
for every even $n$ and for every odd $n\ge2001$. The conclusion is generic in these cases. In particular for $n=84$ this gives the alternatives 131 and 132, improving the common elliptic minimum 133.

The proof allows one extra degree in the comparisons of [all-characteristic-density.md](all-characteristic-density.md). This changes the quantitative phase requirements and also allows the upper slope projection at a shifted join. No assertion of sharpness in the remaining cases is intended.

## An effective rounding estimate within one sector

Write $m=n/2$, $a=\sqrt{r-m^2}$, $\theta=\arctan(a/m)$, $t=2$ for even $n$ and $3$ for odd $n$, and
$$
          \lambda=\pi/(t\theta)=b+\gamma,\qquad 0<\gamma<1.
$$
Use $x=m+a\cot(z(x)\theta)$ in the sector notation of [sector.md](sector.md), so $f(x)=n-r/x$ advances the phase $z$ by one. Write $P=\lceil m\rceil$ and $Q=\lfloor m\rfloor$. Then $z(P)=\lambda$ and $z(r/Q)=\lambda-1$. We use the sector result that the ordinary vanishing degree is $t(b+1)-1$ except possibly when $D=tb+t-1$.

For $n$ even at least 500 or $n$ odd at least 2001, the sum of absolute rounding errors from nonfull maximal forbidden intervals within **one** sector, over any path of at most $(4m+4)/t$ steps with no repeated interval, is strictly below
$$
              \eta=2/5\quad(t=2),\qquad \eta=1/6\quad(t=3).        \tag{1}
$$
This applies to either rounding direction. For the upward slope bounds we can perturb by arbitrarily small strict slacks as well. Indeed in a path of ordinary updates an interval of width less than one cannot be visited twice. For bounds with slack take each slack small enough to preserve this, using the uniform nonfull width bound in [uniform-gap.md](uniform-gap.md).

By the per-sector divisor count in [sector.md](sector.md), it suffices to have some $h\ge1$ with
$$
 \frac1m\sum_{k=1}^h\left(\frac{d(1+kn+k^2r)}{k+m/r}
                         +\frac{d(1-kn+k^2r)}{k-m/r}\right)
       +\frac{4m+4}{tm(h+1-m/r)}<\eta ,                          \tag{2}
$$
where $d$ is divisor count. For $m\ge20000$ use $h=27$ and the estimates
$$
                   d(M)\le C M^{1/6},\qquad C=8,\ 6
$$
respectively, for these primitive Gaussian and Eisenstein norms. To verify them maximize $(j+1)^6/\ell^j$ for each prime power $\ell^j$ dividing $M$. Primes at least 64 give at most one and inert primes are absent. In the Gaussian case use the primes $2,5,13,17,29,37,41,53,61$ with respective maximizing exponents $1,3,1,1,1,1,1,1,1$ under the ramification restriction. Their product of ratios is below $8^6$. In the Eisenstein case use $3,7,13,19,31,37,43,61$ with exponents $1,2,1,1,1,1,1,1$, giving less than $6^6$. These are maxima by the decreasing ratios of successive terms. Since $M\le k^2(m+2)^2$ and $\sum_{k=1}^{27}k^{-2/3}\le7$, the left side of (2) is at most
$$
                \frac{14C(m+2)^{1/3}}{m-1}
                        +\frac{4m+4}{t(28m-1)} .
$$
Both terms decrease and the sum is below (1) at $m=20000$, even replacing the cube root there by 28.

The [integer verifier](one_step_bound.py) checks (2) for the smaller $n$ in the indicated ranges. The square roots of the norms are below $1080200$ for $k\le54,n<40000$, so the eligible prime lists suffice. Run with Python 3, keeping [verify-gap.py](verify-gap.py) and [general-slopes.py](general-slopes.py) in the same directory. The transcript gives largest cutoff 13 in each parity.

## The even case

Let $n=2m\ge4$. For $D=2b$ the ordinary bound already suffices. Otherwise put $j=b+1$ and seek vanishing in degree $2j=D+1$. For $n\ge500$ there is no hit of the full interval $(\lambda-1,\lambda)$ through length $b-1$ since $\gamma>1/2$ and (1) holds, so the maximum ordinary raw slope $x_0$ at length $b$ satisfies
$$
                   z(x_0)>b-2/5>\lambda-7/5 .
$$
All path lengths used in (1) here and below are within the indicated limit, since $\lambda< (3.7m)/t$ in its ranges.

Take $A=\lfloor(m-3)/3\rfloor$ and
$$
                 x=m+1/(m-A),\qquad
       \rho(A)=\arctan(a/(m-A))/\theta .
$$
Here $z(x)=\lambda-\rho(A)$ and $\rho(A)>7/5$. Indeed $\arctan w\ge w/(1+w^2)$ gives the latter bound directly for $m\ge250$. Hence $x_0<x$. This input is admissible by its numerator, and $m<f(x)<r/m$ since $0<A<m/2$. Thus the raw maximum at length $j$ is at most $f(x)$ by the upper rounding rule. All slopes through that length exceed one. For example, through length $b$ a branch can accrue at most (1) before applying a final full rounding, which gives a next phase at most $\lambda+1$.

Apply the even case of [low-projection.md](low-projection.md) to the two halves. The small derivative is injective over the algebraic closure in every characteristic by [all-characteristic-density.md](all-characteristic-density.md), since $A\ge2$ and $m\ge3A+3$. The projected derivative proves the stated upper bound.

For $4\le n<500$ the same verifier checks the upper envelope at length $j-1$ by rounding raw slopes up to the grid of denominator $n^{12}$ before the admissible upward rounding. The bound holds inductively by monotonicity. If this envelope is at most $r/m$, the length-$j$ maximum is at most $m$ and no plus part is present, so the ordinary join has zero kernel by the resolution with the fixed-class avoidance of [chain-monodromy.md](chain-monodromy.md). Otherwise the code checks $A\ge2$ and $x_0<x$ above. This latter check is needed only at 84. In these finite cases the sector support gives slopes above one through $j$ as well. In fact for $D=2b+1$ the earliest first-sector hit is $b$, and one further step from $m$ gives $m-1/m>1$. The $n=2$ case is in [weighted-certificate.md](weighted-certificate.md).

## The odd case

Take $n=2m\ge2001$ odd. If $D=3b+1$ the ordinary bound suffices. For the other two cases set $D+1=3j+u$ and $\delta=\lambda-j$. Use the following inputs.

| $D$ | $j$ | $u$ | $\delta$ | $A_x$ | $A_y$ |
|---|---|---|---|---|---|
| $3b$ | $b$ | 1 | $(0,1/3)$ | $\lfloor 7m/20\rfloor$ | $\lfloor11m/50\rfloor$ |
| $3b+2$ | $b+1$ | 0 | $(-1/3,0)$ | $\lfloor9m/50\rfloor$ | $\lfloor3m/8\rfloor$ |

Write
$$
          x=P+\frac1{Q-A_x},\qquad y=Q+\frac1{P-A_y},
                    \qquad \sigma=n-y .
$$
These are the small inputs and the new endpoint bound of [outer-blocks.md](outer-blocks.md). The exact phase identities are
$$
            z(x)=\lambda-\rho(A_x),\qquad
            z(\sigma)=\lambda+\rho(A_y)
$$
by the arctangent addition formulas, using $P-m=1/2$ and $a^2=3/4$. With $\eta=1/6$ we have
$$
 \rho(A_x)>1+\delta+\eta,\qquad
  1<\rho(A_y)<1.61,\qquad 2\rho(A_y)>3+\delta-u+\eta .              \tag{3}
$$
For direct bounds when $A=\lfloor cm\rfloor$, use
$$
 \frac{m}{(1-c)m+1}\frac1{1+a^2/((1-c)m)^2}
       \ \le\ \rho(A)\ \le\ \frac{1+a^2/m^2}{1-c}.
$$
In the two rows of the table the lower bounds for $\rho(A_x)$ exceed $1.53,1.21$, respectively, and those for $\rho(A_y)$ exceed $1.27,1.59$.

No branch can encounter the full interval before length $j-1$ since $j-2+\eta<\lambda-1$. Thus by (1) the raw maximum $x_0$ at $j-1$ has phase at least $j-1-\eta$, giving $x_0<x$ by (3). Both $x,y$ are admissible by numerator less than $r$, and
$$
             P<f(x)<r/Q,\qquad Q<f(y)<r/P,\qquad
                            f(f(P))<\sigma<f(P).
$$
The first two follow by substitution since $A_x,A_y\le3m/8$, and the last follows from (3). The raw maximum at $j$ is at most $f(x)$ as in the even argument. All raw slopes through $j+2$ are above one, since before the first full interval the phase gain from rounding is at most (1), a full rounding costs at most one, and on the next sector the same estimate (1) applies. In particular the phase is below $\lambda+4$ throughout these steps. The slopes $P,f(P)$ are admissible, as checked in [density-one.md](density-one.md). At equalities use the same fixed-class avoidance as before. These are precisely the endpoint conditions in the [low projection version](low-projection.md) of the outer comparison.

Use the unequal comparison in [all-characteristic-density.md](all-characteristic-density.md), with the order $(p,q,A,A')=(P,Q,A_x,A_y)$ in the first row, and $(Q,P,A_y,A_x)$ in the second. The latter is just reversal of the two factors. To check its size hypotheses, $A\le3m/8$, $A'\le11m/50$, and each exceeds 10. In particular they are within the [lifting range](unequal-lift.md). For $T=\lfloor q/2\rfloor+20$ we have
$$
           (p+q+T+1)A\le(5m/2+22)\,3m/8 < r-2q-1 .
$$
Both index sets of that lifting lemma have each interval of length at least $m/8-6\ge100$. Their sizes $q-2A-4$ and $p-2A'-4$ are at least $m/4-5$ and $14m/25-5$, respectively. These bounds imply all the inequalities in (1) of [unequal-separation.md](unequal-separation.md), using $m\ge1000$. This proves the small derivative condition in every characteristic.

After the two lattice changes at length $j+2$ the remaining number of sites is $k=j+u-4$. Starting at $\sigma$ take the strict admissible path from the outer comparison, at each step moving the input slope up by an arbitrarily small amount before rounding upwards. Choose the extra perturbations so that the entire phase loss, including rounding, is below $\eta$, possible by the strict bound in (1). With no loss the phases would run from $z(\sigma)$ to
$$
              z(\sigma)+k=2\lambda+\rho(A_y)-\delta+u-4 .
$$
They stay strictly inside the second sector and before the second full interval, since $\rho(A_y)<1.61$ and $u-\delta<1$ in the first row and $<1/3$ in the second. Even subtracting $\eta$ at any step leaves the phases greater than $\lambda$. This validates the sector used for (1) by induction. If the final slope is $z_k^*$, then (3) gives
$$
     z(z_k^*)+z(\sigma)>2z(\sigma)+k-\eta>3\lambda-1.
$$
Equivalently $z_k^*\sigma<r$ by phase reflection. This proves the remaining path condition of the outer comparison.

All arguments in the outer and even comparisons use just the indicated tested degree and the endpoint hypotheses. No requirement that this degree itself be the first nonpositive index enters the upper-bound proof. We have proved vanishing at $D+1$ by one homogeneous relation family. Its independence, the lower bound and genericity over every infinite field follow from [boundary.md](boundary.md). In particular no conclusion over every finite field is used or implied.
