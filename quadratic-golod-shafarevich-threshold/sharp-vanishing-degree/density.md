# Sharpness on a set of density at least 47/144

This refines [degree-estimate.md](degree-estimate.md). It applies in characteristic zero and, for each $n$, over infinite fields of characteristic prime to $r=\lfloor n^2/4\rfloor+1$ by [characteristics.md](characteristics.md).

**Theorem.** Set
$$
 t(n)=\begin{cases}
 2&n\equiv0\bmod4,\\
 4&n\equiv2\bmod4,\\
 3&n\text{ odd},\ 3\nmid n,\\
 6&n\text{ odd},\ 3\mid n .
 \end{cases}
$$
For all $n$ outside a set of natural density zero,
$$
 D(n)\le\nu_K(n)\le t(n)\left\lceil\frac{D(n)+1}{t(n)}\right\rceil-1.
                                                               \tag{1}
$$
Thus for almost every $n$ the additive error is at most five. In particular the set of $n$ for which the lower bound is attained in characteristic zero has lower natural density at least
$$
     \frac14\frac12+\frac14\frac14+\frac13\frac13+\frac16\frac16
                     =\frac{47}{144}.
$$
This is a sufficient condition. The proof gives no obstruction to equality for the other $n$.

Use $m,a,\tau,\theta,\phi,T,j$ and the forbidden intervals of [degree-estimate.md](degree-estimate.md). Write $L=\pi/\theta$, so that $D=\lfloor L\rfloor$ for $n\ge4$ by irrationality in [boundary.md](boundary.md). Divide all angular lengths by $\theta$. An unrounded step increments $z=\phi(x)/\theta$ by 1, starting at $z=1$ and ending as soon as $z\ge L-1$. A forbidden interval of width one in these units will be called a full interval.

## All the full intervals

By (2) of the degree estimate, these are precisely the ones with $j=0$. For such an interval let $g=\gcd(p,r)$. Since $r\mid pu$ and $p,u$ are coprime, $g$ and $r/g$ divide the respective positive integer norms in
$$
         |p-q\tau|^2 |u-v\tau|^2 = r .
$$
Thus $|p-q\tau|^2=g$. Also $g\mid n$, by $T+m=pu+rqv-npv=n$. The second endpoint is uniquely given by
$$
                    u=rq/g,\qquad v=(nq-p)/g.                 \tag{2}
$$
Indeed $(p-q\tau)\overline{(u-v\tau)}=\bar\tau$ by the dot product and determinant equations.

The possibilities for the first endpoint are as follows. All of them give full intervals by (2) for sufficiently large $n$.

| Parity | $g$ | condition | $(p,q)$ | $\phi(p/q)$ |
|---|---:|---|---|---|
| even | 1 | always | $(m,1)$ | $\pi/2$ |
| even | 2 | $m$ odd | $(m\pm1,1)$ | $\pi/4,3\pi/4$ |
| odd | 1 | always | $(m\pm1/2,1)$ | $\pi/3,2\pi/3$ |
| odd | 3 | $3\mid n$ | $(m\pm3/2,1),(n,2)$ | $\pi/6,5\pi/6,\pi/2$ |

To see completeness, $\gcd(n,r)$ is at most 2 in the even case and divides 3 in the odd case. Now solve $(p-mq)^2+a^2q^2=g$ for $q\ge1$ with $g\mid p$. Conversely the entries in the table have the required gcd with $r$, and (2) gives $uq-pv=1$ and $r\mid pu$. Consequently in normalized phase the full intervals are exactly
$$
                (k\lambda-1,k\lambda),\qquad
        1\le k<t,\qquad \lambda=L/t,\quad t=t(n).               \tag{3}
$$
They are maximal forbidden intervals, since all forbidden widths are at most one.

## All other rounding losses total $o(1)$ for almost every $n$

First exclude $n$ for which some $0<j<n^{1+1/8}$ satisfies $r\mid j(j+n)$. These $n$ have density zero. On $N\le n<2N$ put $b=j(j+n)/r$, so $1\le b=O(N^{1/4})$. With $\delta=4r-n^2$ fixed according to parity, we obtain
$$
             (2j+n)^2=(b+1)n^2+\delta b.
$$
For fixed $b,\delta$, the distinct possible rational numbers $(2j+n)/n$ are strictly decreasing with $n$. They lie in an interval of length $O(\sqrt b/N^2)$ starting at $\sqrt{b+1}$ and are separated by at least $1/(4N^2)$. Thus there are $O(1+\sqrt b)$ possibilities. Summation bounds the exceptions in this block by $O(N^{3/8})$, as claimed.

Now use the split construction of the degree estimate, choosing the arbitrarily small perturbations of nonsplit points to lose less than $n^{-3}$ in normalized phase each. It uses $O(n)$ steps. For $j>0$ the normalized width is at most $n/j$. The congruence count and divisor argument of the degree estimate show that for $1\le J\le n^3$ the number of forbidden intervals with $J\le j<2J$ is
$$
                  O_\eta\big((1+J/n^2)n^\eta\big)
$$
for every $\eta>0$. Indeed there are at most $(1+J/r)2^{\omega(r)}$ choices of $j$ up to an absolute factor, and the norm product is polynomially bounded in $n$. Each interval is used at most once. Summing dyadically from $J=n^{1+1/8}$ to $n^3$ gives a total loss
$$
              O_\eta\big(n^{-1/8+\eta}+n^{-1+\eta}\log n\big).
$$
Larger $j$ cost at most $n^{-2}$ per step. Thus, before a possible cutoff at $x=1$, the total loss besides the full intervals is $o(n^{-1/16})$ for nonexceptional $n$, taking for example $\eta=1/32$.

## Following the phase

On each residue class modulo 12 the integer $t$ and parity are fixed. We have
$$
 \lambda=\frac{\pi n}{t\sqrt{\delta}}+O(1/n)
$$
and the coefficient is irrational. By equidistribution of irrational rotations, the fractional parts of $\lambda$ are uniformly distributed on each such class. In particular we can drop a further density-zero set to arrange
$$
           n^{-1/16}<\gamma=\{\lambda\}<1-n^{-1/16}.
$$
For this last assertion it suffices to apply equidistribution to fixed neighborhoods of 0 and 1, then shrink them.

Write $\lambda=b_0+\gamma$ with $b_0$ integral. Until the first full interval, the raw phase at index $i$ is $i$ minus earlier losses. For large $n$ it first falls in $(\lambda-1,\lambda)$ at index $b_0$. Rounding sends it to $\lambda-1$. Following a reset to $k\lambda-1$, it takes exactly $b_0+1$ further steps to reach the next open full interval if there is one. Indeed after $b_0$ steps the phase is still at most $(k+1)\lambda-1-\gamma$, whereas the next raw step gives $(k+1)\lambda-\gamma$ minus at most $o(n^{-1/16})$. No other interval can override a full interval by maximality. Its upper slope endpoint is split.

After the final reset, $b_0+1$ steps reach the terminal phase $L-1$ or beyond by the same estimate. The cutoff at slope one does not interfere, since $\phi(1)/\theta=L-1-O(1/n)$, and before this last step the phase is at most $L-1-\gamma$. The resulting index is
$$
             b_0+(t-1)(b_0+1)=t(b_0+1)-1.
$$
This equals the right side of (1). The elliptic criterion proves (1).

Finally this bound coincides with $D$ exactly when $\lfloor t\gamma\rfloor=t-1$. On each residue class this has frequency $1/t$. Weighting by the four class densities gives the asserted lower density of sharp cases. The density concerns a growing number of generators at the minimal relation count, independently of any fixed-degree limit.
