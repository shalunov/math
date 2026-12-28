# A moving-degree estimate

Write $\nu_K(n)$ for the minimum first zero at $r=\lfloor n^2/4\rfloor+1$ and $D(n)$ for the integer lower bound in [boundary.md](boundary.md).

**Theorem.** Over every field of characteristic zero, for every $\varepsilon>0$,
$$
                  D(n)\ \le\ \nu_K(n)\ \le\ D(n)+O_\varepsilon(n^\varepsilon).
                                                                  \tag{1}
$$
Thus the optimal leading constants for first vanishing at this *fixed relation count* are $\pi/2$ for even $n$ and $\pi/\sqrt3$ for odd $n$. Both degree and generator count grow here. This does not follow by taking the fixed-degree limit in results on minimal numbers of relations.

The proof uses only the split case of [elliptic.md](elliptic.md). No hypothesis on square factors of $r$ is needed. An additive error in (1) remains, so this estimate alone does not settle exact equality.

## Farey intervals

Throughout take $n\ge4$, $m=n/2$, $a=\sqrt{r-m^2}$, $\theta=\arctan(a/m)$, and $\tau=m+ia$. The forbidden intervals in the interpolation theorem are
$$
 I=(p/q,u/v),\quad p,q,u,v\in\mathbb Z_{>0},\quad uq-pv=1,\quad r\mid pu .
$$
Every rational strictly inside a pair of neighboring fractions is a positive integer combination of their two primitive column vectors in numerator-denominator coordinates, after reduction. This follows by inverting their unimodular matrix. In particular its denominator is at least the sum of theirs. Hence no such open interval contains an integer. Starting at consecutive integers, successive subdivision at the mediant gives all neighboring intervals in that unit interval. Indeed a pair other than consecutive integers has one of its two column vectors componentwise larger, and subtracting the smaller gives its parent. The denominator sum then decreases. It follows that two such open intervals are disjoint or nested. At a nonintegral rational the unique chain of strictly containing intervals is finite and is found by ordinary mediant subdivision, stopping when the given point is the mediant.

Consequently, for $1<y\le n$ rational in some forbidden interval, the largest such interval exists. Both its endpoints are admissible, and the upper endpoint is the least admissible rational $\ge y$. Each endpoint is split, since $\gcd(p,u)=1$ and $r\mid pu$. For an admissible nonsplit $y$, admissible split rationals exist arbitrarily close on the right. Indeed choose arbitrary rationals above $y$ tending to it with numerators coprime to $r$, for instance by using numerators $1\bmod r$ and growing denominators. For those inside forbidden intervals pass to the upper endpoint of the largest such interval. These still tend to $y$. Otherwise finitely many intervals of length at least a fixed positive constant in a bounded range would suffice to give one with left endpoint $y$ or containing $y$, both impossible. Finiteness follows from the length $1/(qv)$. This proves the approximation claim.

## Angle loss and its arithmetic

Define the increasing phase along decreasing slopes by
$$
     \phi(x)=\arg(x-\overline{\tau})\in(0,\pi).
$$
We have $\phi(n)=\theta$, $\phi(0)=\pi-\theta$, and for $x>0$,
$$
      \phi(f(x))=\phi(x)+\theta,\qquad f(x)=n-r/x,
$$
since $f(x)-\overline{\tau}=\tau(x-\overline{\tau})/x$. The loss on rounding upwards within $I$ is at most its angular width $\Delta_I=\phi(p/q)-\phi(u/v)$.

No forbidden interval contains $m$. This is immediate for integral $m$, and in the half-integral case the only neighboring interval strictly containing $m$ is between the two adjacent integers, whose product is $r-1$. Now set
$$
 T=(p-mq)(u-mv)+a^2qv=pu+r qv-m(pv+uq).
$$
We have $T>0$, and taking the dot product and determinant of the corresponding planar vectors gives
$$
 T^2+a^2=|p-q\tau|^2 |u-v\tau|^2,\qquad
             \Delta_I=\arctan(a/T).
$$
The squared norms on the right are positive integers $p^2-npq+rq^2$ and $u^2-nuv+rv^2$. Their product is divisible by $r$ since $\gcd(p,u)=1$ and $r\mid pu$. Thus $T\ge m$. Writing $j=T-m=pu+rqv-nuq$ gives
$$
 j\in\mathbb Z_{\ge0},\quad r\mid j(j+n),\qquad
 \frac{\Delta_I}{\theta}\le1.                                  \tag{2}
$$
In particular $f(u/v)\le p/q$. For $j\ge n^2$ we have the stronger bound $\Delta_I/\theta\le1/n$, since $a/\theta\le r/m\le n$ by $\arctan t\ge t/(1+t^2)$.

The number of forbidden intervals with $0\le j<n^2$ is $O_\varepsilon(n^\varepsilon)$ for every $\varepsilon>0$. Here are the details.

* Modulo each prime power dividing $r$, the congruence in (2) has at most two solutions, since a prime common to $n$ and $r$ occurs only to the first power in $r$. Indeed $r=m^2+1$ in the even case and $4r=n^2+3$ in the odd case. Thus the number of possible $j$ is at most $4\cdot 2^{\omega(r)}$, where $\omega$ counts distinct prime factors.
* For each such $j$ let $M=j(j+n)+r=O(n^4)$. The norm $|p-q\tau|^2$ is a positive divisor of $M$. In fact $p-q\tau$ itself divides $M$ in the Gaussian integers for even $n$ and the Eisenstein integers for odd $n$. These are Euclidean rings with the usual squared norm, as seen by choosing the nearest lattice point. In either ring the number of divisors of $M$ including associates is at most $6d(M)^2$, where $d$ is the ordinary positive divisor count. Each rational prime to exponent $h$ contributes at most $(h+1)^2$ choices, including the ramified case $2h+1$. For each $p,q$ the dot product $T$ and determinant condition determine $u,v$ uniquely.
* Finally $2^{\omega(r)}\le d(r)$ and $d(k)=O_\eta(k^\eta)$ for every $\eta>0$. The latter follows by using $h+1\le 2^h\le \ell^{\eta h}$ at every sufficiently large prime $\ell$, and a constant factor for each of the finitely many remaining primes. Taking $\eta$ sufficiently small proves the count.

## Constructing the sequence

Start at $x_1=n$, admissible and split. Indeed $\gcd(n,r)$ contains only primes occurring in $r$ to the first power. At $x_i$ compute $y=f(x_i)<x_i$.

1. Stop if $y\le0$. If $0<y\le1$, take $x_{i+1}=1$ and stop there since $f(1)<0$.
2. If $y>1$ lies in a forbidden interval, take the upper endpoint of the largest such interval. This is strictly less than $x_i$. Otherwise admissibility of $x_i$ forces $x_i$ to be that endpoint, contradicting $f(u/v)\le p/q$.
3. For admissible $y>1$ keep it if split. Otherwise choose an admissible split point between $y$ and $x_i$ so close to $y$ that the phase loss is less than $\theta/n$.

All steps satisfy the criterion of [elliptic.md](elliptic.md). Each interval used in step 2 can be used at most once, since its upper endpoint enters a strictly decreasing sequence. With $B$ the number of intervals counted above, among any $s-1$ transitions the total phase loss is at most $\theta(B+(s-1)/n+1)$, including a possible final cutoff at $1$. Thus
$$
  \pi>\phi(x_s)\ \ge\ s\theta-\theta(B+(s-1)/n+1).
$$
This proves termination and gives $s+1\le D(n)+O(B+1)$, since $D(n)=\pi/\theta+O(1)=O(n)$. The interpolation construction shows vanishing by $s+1$, which proves (1).

## Exact cases from the same method

For exact calculations [slopes.py](slopes.py) keeps the least admissible bound, even when nonsplit. It verifies the separate hypothesis on successive nonsplit terms in [elliptic.md](elliptic.md). For $4\le n\le100$ the script certifies equality over characteristic zero for
$$
\begin{gathered}
10,\ 11,\ 12,\ 13,\ 20,\ 23,\ 30,\ 31,\ 33,\ 38,\ 41,\ 44,\ 48,\ 52,\\
58,\ 59,\ 61,\ 66,\ 69,\ 72,\ 76,\ 79,\ 80,\ 86,\ 89,\ 94,\ 99,\ 100 .
\end{gathered}
$$
Run `python3 slopes.py 4 100` to reproduce the list. To check a single case use e.g. `python3 slopes.py 10 --slow`. The elementary walk checks the entire chain of strictly containing neighboring intervals, stopping at the first forbidden interval or at the target mediant. The fast option groups consecutive replacements of $p$ by $p+i u$ (or the other endpoint symmetrically). It solves $u(p+i u)=0\bmod r$ exactly after division by $\gcd(u,r)$. No skipped intermediate interval can therefore be the first forbidden one. A larger bound for an omitted $n$ is inconclusive.
