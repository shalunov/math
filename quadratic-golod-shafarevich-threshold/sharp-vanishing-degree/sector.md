# A perfect-power formula for the obstruction at the target degree

Let $n\ge4$, $p=\lceil n/2\rceil$, $q=\lfloor n/2\rfloor$, $r=pq+1$ and $t=2$ for even $n$, $t=3$ for odd $n$. Let $H(z)=\sum h_i z^i$ be the generic Hilbert polynomial for the **common elliptic family** of [endpoint-spectrum.md](endpoint-spectrum.md) in any characteristic. Write $D$ for the universal lower bound in [boundary.md](boundary.md), $b=\lfloor D/t\rfloor$, $u=D-tb$ and $D_E$ for the optimal vanishing degree in this family.

**Theorem.** For a polynomial $C$ with nonnegative integral coefficients,
$$
    (1-nz+rz^2)H(z)=1+C(z)^t.                                   \tag{1}
$$
The first positive defect in the last-relation sequence occurs in degree $t\operatorname{ord}_0 C$ and
$$
                          D_E=t\deg C-1.
$$
In fact $C$ has one of the following three forms. Put
$$
 A=c_b-pc_{b-1},\qquad B=rc_{b-1}-qc_b,\qquad
 C_*(z)=z^b(B+rAz),
$$
where $c_i$ are the inverse-series coefficients. Both $A$ and $B$ are positive.

| Form | Condition | First positive defect | $D_E$ |
|---|---|---:|---:|
| $C_*$ | possible for every remainder $u$ | $tb$ | $t(b+1)-1$ |
| $C_*+Jz^{b-1}(1-nz+rz^2)$ | $J>0$ integral and $u=0$ | $t(b-1)$ | $t(b+1)-1$ |
| $C_*+Jz^b(1-nz+rz^2)$ | $J>0$ integral and $u=t-1$ | $tb$ | $t(b+2)-1$ |

In particular in the first row with $u=0$ we have $h_i=c_i$ for $i<D$, and $h_D=c_D+B^t$. In the third row the obstruction to sharpness is exactly the extra contribution to $H$ obtained by replacing $C_*$ by $C$ in (1). This computes a specific defect space. Removing it by a change of presentation is a further problem.

## A linear update with splitting

Use degree and rank columns and set
$$
 M=\begin{pmatrix}n&-r\\1&0\end{pmatrix},\qquad
 S=M-qI=\begin{pmatrix}p&-r\\1&-q\end{pmatrix},\qquad
 d=(1,0)^{\mathsf T}.
$$
Here $S$ has determinant one, trace zero or one, and $S^t=-I$. In decreasing slope order the rays $d,Sd,\ldots,S^td$ are $\infty,p,-\infty$ or $\infty,p,q,-\infty$. We keep the two horizontal rays distinct. The sectors are the closed cones between successive rays in the upper half-plane.

First work between $d$ and $Sd$. Start with one copy of $d$. On a primitive column $(a,b')$ apply $M$ to obtain $(a',b'')$. For a slope $x=a'/b''$ not strictly inside a forbidden interval of [general-pairs.md](general-pairs.md), retain the primitive column with multiplicity $\gcd(a',b'')$. Otherwise split the column at the maximal such interval $(l/k,h/j)$, as
$$
  (a',b'')=(hb''-ja')(l,k)+(ka'-lb'')(h,j).                   \tag{2}
$$
All multiplicities add, and multiply along a path. The identity uses $hk-lj=1$. Stop each path on reaching $Sd=(p,1)$. Let $C_i$ be the total weight stopped at step $i$, and put $C(z)=\sum C_i z^i$.

This procedure stays in the first sector. The last open gap $(p,r/q)$ is a maximal forbidden interval and $M(r,q)^{\mathsf T}=rSd$. Thus any retained ray before $Sd$ has slope at least $r/q$. Its raw image has slope at least $p$. The interval is maximal since no positive Farey interval can have the integer $p$ in its interior, and the larger intervals with the same lower endpoint and determinant one have upper numerators $pj+1$ with $j<q$, below $r$. The first raw image $n$ is itself admissible. Termination also follows from the phase estimate in [constant-gap.md](constant-gap.md). Each nonfinal rounding loses strictly less than one step in phase, bounded away from one for fixed $n$, except possibly the rounding up to $r/q$ in the last gap, from which the next step finishes.

## Passage through all sectors

Continue the update after the first hit by applying the identical rule conjugated by $S$ on the next sector, and by $S^2$ on the third if present. $M$ commutes with $S$, and $S$ acts unimodularly. The forbidden endpoint test is invariant since the new numerator is congruent to $p$ times the old one modulo $r$, with $p$ a unit. Within sectors, neighboring rays and nesting are preserved. Positive Farey intervals cannot straddle a finite sector boundary because it is integral. Thus the rule on any ordinary positive input of slope greater than one is unchanged. More explicitly all intervals needed on the first sector have finite endpoints, and an interval meeting its interior cannot extend beyond the sector unless it has a horizontal endpoint. Such a neighboring interval would have an integral finite endpoint divisible by $r$, hence cannot contain any first-sector input at most $n<r$. The other sectors have no interior horizontal boundary.

At the final sector $S^{t-1}$ maps $x$ to $q-1/(x-p)$. The gap $(p,r/q)$ becomes $(-\infty,0)$, with endpoint columns $-d,(0,1)^{\mathsf T}$. A negative raw column $(a',b'')$ therefore splits into $-a'$ copies of $-d$ and $b''$ copies of $(0,1)$. Likewise $(0,1)$ in **slope** is a gap, so for $0<a'<b''$ we retain $a'$ copies of $(1,1)$ and $b''-a'$ copies of $(0,1)$. To check this last assertion directly, its first-sector preimage is
$$
               (p+1/q,\ p+1/(q-1)),
$$
a forbidden neighboring interval. Any larger forbidden interval in that sector containing it would have to give a larger forbidden interval containing $(0,1)$ in the last sector. A finite such interval is impossible by integrality, and the unique possible left-horizontal enlargement with right endpoint $1$ fails the divisibility test. The same observation excludes spurious enlargements on ordinary positive slopes in the final sector since a left-horizontal enlargement there would end at a multiple of $r$ in $(0,q]$.

Discard $-d$ on arrival, but record its weight. Each sector has identical first-passage polynomial, so the weights discarded over the full process have generating function $C^t$. The survivors at step $i$ have first coordinates adding to $h_i$. Indeed the [endpoint recursion](endpoint-spectrum.md) splits **before** applying $M$, whereas we split **after** applying it. On positive slopes above one, applying $M$ to the two endpoints in (2) contributes their weights times $\gcd(l,r)$ and $\gcd(h,r)$ after primitive reduction. These are exactly the two factors $g,e$ in that recursion. For $0<x\le1$ the retained slope-one copies give the indicated number of copies of slope $n-r$ at the next raw step. The zero rays contribute only to the discarded weight next time, and no nonpositive slope contributes to the next section count.

The survivors' second coordinates add to $h_{i-1}$, since the second row of $M$ is $(1,0)$ and discarding a horizontal column preserves that sum. By (2), the only change in the column sum from the linear update is adding back $d$ times the discarded weight. This proves (1) starting at $(h_0,h_{-1})=(1,0)$. The assertions concerning the two extreme degrees follow immediately. The [elliptic optimum](chain-monodromy.md) equals the generic vanishing degree by openness.

## Width of the first-passage polynomial

Use $\theta,\tau=m+ia$, $m=n/2$, $a=\sqrt{r-m^2}$ and the phase $\arg(x-\bar\tau)/\theta$ from [constant-gap.md](constant-gap.md). Its values at $d$ and $Sd$ are $0$ and $\lambda=\pi/(t\theta)=b+\gamma$ with $0<\gamma<1$. Applying $M$ advances by one in phase. Applying $S$ advances by $\lambda$, since the linear form $(a',b'')\mapsto a'-\bar\tau b''$ is multiplied by $\tau-q=\exp(i\pi/t)$. Hence each first-sector maximal gap other than $(p,r/q)$ has $t$ finite copies of equal phase width starting at nonnegative slopes. A copy can start at zero only in the last sector, and the unique maximal gap starting there is $(0,1)$.

For $n\ge500$ choose the cutoff $k_0\le10$ with $C_{k_0}<1$ in (1) of [uniform-gap.md](uniform-gap.md). Its divisor count for non-full intervals applies unchanged when $(0,1)$ is included. Indeed in the notation there this interval has $(p,q,u,v)=(0,1,1,1)$, $j=r-n$ and contributes the factorization $(1-\tau)(-1)=\tau-1$ in the second row for $k=1$. The first factor has negative imaginary part and still determines the entire interval. Since the phase width determines $j$, the copies are either all counted or all in the tail. Thus the total first-sector cost for $k\le k_0$ is bounded by
$$
 P=\frac1m\sum_{k=1}^{k_0}
 \left(\frac{d(M_+)}{k+m/r}+\frac{d(M_-)}{k-m/r}\right).
$$
Here the summands use $M_\pm=1\pm kn+k^2r$ and $d$ denotes divisor count. Each gap is used at most once along a path since its phase width is at most one. For $k>k_0$ each cost is at most $c=1/(m(k_0+1-m/r))$. With $h_0'=(4m+4)/t$ we have
$$
                         P+c h_0'<1/t.
$$
A path of length $i$ hitting $Sd$ satisfies $|i-\lambda|\le 1+P+ci$, counting the entire last gap at cost one. If $i\ge h_0'$, then $i-\lambda\ge4/t+i-h_0'$ since $\lambda\le4m/t$. This is impossible as $c<1$ and $1+1/t\le4/t$. Thus
$$
                     |i-\lambda|<1+1/t.                         \tag{3}
$$
All indices belong to $[b-1,b+2]$. An index $b-1$ requires $\gamma<1/t$, and an index $b+2$ requires $\gamma>1-1/t$. Since $u=\lfloor t\gamma\rfloor$ these two conditions force the stated remainders.

For $4\le n<500$ [sector-width.py](sector-width.py) checks the same support and remainder assertions directly. The map $x\mapsto n-r/x$ and the two endpoint roundings are increasing in the weak sense. Rounding the raw image down to the grid of denominator $n^{10}$ before taking the lower admissible endpoint therefore gives a path arriving no later than any true path. The reverse choices give an upper bound on the last arrival. The program verifies that these paths stay in the sector until reaching $p$. It obtains $[b,b+1]$ as an enclosing interval for 493 inputs, $[b-1,b+1]$ at $43,91$ with $u=0$, and $[b,b+2]$ at $84$ with $u=1=t-1$.

## Identifying the coefficients

The same eigenform evaluated through the first-passage calculation yields
$$
                    \sum_i C_i\tau^{-i}=(\tau-q)^{-1}.           \tag{4}
$$
Indeed at each step the linear form is multiplied by $\tau$ before splitting, so its value discounted by $\tau^{-i}$ is conserved when summing over the stopped and surviving paths. The initial value is one and the final column for each path is $Sd$. The arguments of the contributing rays are $-i\theta$, with $0<i\le b+2<\pi/\theta$, and the argument on the right is $-\lambda\theta$. Positive coefficients and nonintegrality force the support to meet both sides of $\lambda$. Thus $\min i\le b$ and $\max i\ge b+1$ in the support.

The two adjacent indices $b,b+1$ support a unique real solution to (4) and its coefficients are positive by the same argument comparison. The column identity
$$
        M^b d=(c_b,c_{b-1})^{\mathsf T}
              =B(p,1)^{\mathsf T}+A(r,q)^{\mathsf T},
         \qquad M(r,q)^{\mathsf T}=rSd
$$
identifies that solution as $C_*$. Since $\tau^{-1}$ has minimal polynomial proportional to $1-nz+rz^2$, (4) makes $C-C_*$ an integral multiple of this primitive polynomial by Gauss's lemma. The support bounds leave at most a single monomial in the quotient. Its coefficient is positive in the two exceptional cases, from the extreme coefficient of $C$. This proves the table and (1).

