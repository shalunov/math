# Two elementary unequal-degree Fourier rank lemmas

These lemmas isolate two auxiliary rank arguments for a proposed unequal-degree comparison. They have no unconditional implication for the vanishing degree without the other comparison steps.

Throughout, the ground field is algebraically closed of characteristic zero, $p,q\ge100$, $p-q=\pm1$, $n=p+q$, $r=pq+1$. Put $P_d(t)=\sum_{j=0}^d t^j$. If $t^r=-(-1)^p$ then
$$
       P_q(t)P_p(-t^q)=
          \sum_{i=1}^{q-1}\sum_{j=1}^{p-1} (-1)^j t^{i+qj}.        \tag{1}
$$
Indeed the terms at $i=0,q$ telescope except at the ends, and those at $j=0,p$ cancel the two ends. Use also the formula with $p,q$ interchanged. Averages below are over $Y\in\mu_r$.

## Two sets of short moments

On the $r$ labels $U^r=-(-1)^p$ put $t=U/Y$. For interior polynomials $g(Y)$ supported in degrees $1,\ldots,n-1$, set
$$
\begin{aligned}
 D_d(g,z;U)=\operatorname{avg}_Y\,Y^{pd}(1-z/Y)g(Y)
       \left[P_q(t)P_p(-t^q)(1+z^q U^{-q})
       +\sum_{k=1}^{q-1}(t^{q-k}-t^{-k-1})(z/Y)^k\right],
                               \quad 0\le d<q .                    \tag{2}
\end{aligned}
$$
Let $T=\lfloor q/2\rfloor+20$.

**Lemma 1.** The following two groups of rows, each multiplied by the powers $U^j$ for $0\le j<T$, jointly span the functions on all $r$ labels.

* The first uses $g=Y^q$ and the first nonzero coefficient of each $D_d$ in the limit $z\to0$.
* For the second take any fixed nonzero $\zeta$, put $a=\lfloor q/2\rfloor$, $b=q+4$ and use any $z$ with $z^q=\zeta$, setting
$$
                   (1-z/Y)g(Y)=Y^a-z^{a-b}Y^b .
$$
This is an interior polynomial choice since the numerator vanishes at $z$.

Moreover if only the first group is known to annihilate a vector, the equations in the second group used in the proof are independent of the choice of $q$-th root of $\zeta$, modulo the first group.

**Proof.** With a monomial $Y^e$ in the product $(1-z/Y)g$, (1) selects the residue $pd+e$ modulo $r$ for the first part of (2), if it has the indicated interior form. The boundary sum contributes only at residues $q,-1$ because of the factor $(z/Y)^k$.

In the first group at $d=0$ the linear coefficient is a nonzero multiple of $U^{q-1}$ from $k=1$. For $d>0$ the constant term is a nonzero multiple of $U^{pd+q}$ except when $p=q-1$ and $d=q-1$. In fact $pd+q=q(d+1)+(p-q)d$ has the required interior form apart from this case. In the exception $pd+q=r$, the constant and linear terms vanish and the quadratic coefficient is a nonzero multiple of $U^{-2}$ from $-z/Y$ and $k=1$. These power rows, with their shifts, include all powers indexed modulo $r$ by
$$
                     pj+i,\qquad 0\le j<q,\qquad 2\le i\le T-4.      \tag{3}
$$
Indeed the initial exponents are within two of $p(d+1)$, with the last one congruent to $-2$ modulo $r$.

Let $x(e)$ be the moments of an annihilating vector against $U^e$, extended by $x(e+r)=-(-1)^p x(e)$. By (3), the only possibly nonzero indices are covered by
$$
         x_d(i)=x(pd+i),\qquad 0\le d<q,\qquad i\in I=[T-3,p+2].
$$
We include an extra zero at the right where necessary, allowing for $r=pq+1$. For every $d$ both adjacent indices $T-4,p+3$ are zero by (3).

In the second group neither $pd+a$ nor $pd+b$ hits the two boundary residues. For $T-4\le i\le p+3$ use the power $j=i-a$, which lies in $[0,T-1]$. The terms from $b$ vanish by (3), since both $pd+b+j$ and $pd+b+j-q$ lie in that set modulo $r$. For $a$, the interior exponents in (1) occur at every $1\le d<q$ except
$$
             d_*=q-a\quad(p=q+1),\qquad
             d_*=a\quad(p=q-1).
$$
This follows by writing $pd+a=qd+(p-q)d+a$. The remaining equations say
$$
             x_d(i)+\zeta\,x_{d-1}(i+p-q)=0
                     \qquad (1\le d<q,\ d\ne d_*) .               \tag{4}
$$
Indeed use $pd+i-q=p(d-1)+i+p-q$. Truncating each $x_d$ to $I$ and extending by zero, (4) is an identity on the whole integer line since it was tested also at both adjacent indices. There are two chains of consecutive $d$, with $d_*$ and $q-d_*$ vertices. Each has at least $|I|$ edges, since $|I|=p-T+6$. Along every edge the support must translate one place in the same direction. No nonempty support can remain in $I$ throughout such a chain. Thus all moments vanish. Fourier inversion proves the lemma, including the last assertion since only $\zeta$ appears in (4).

## Two functions sharing a longer set of moments

Now use labels $V^r=-(-1)^q$ and $t=Y/V$. For interior $g$ define
$$
      L_d(g;V)=\operatorname{avg}_Y
             Y^{qd+1-p}g(Y)P_p(t)P_q(-t^p),\qquad 0\le d<p .         \tag{5}
$$
Here a row is a pair of functions of $V$, one for each of two polynomials $g_1,g_2$.

**Lemma 2.** For general $g_1,g_2$ the rows $(L_d(g_1),L_d(g_2))$ times $V^i$, $0\le i<24q$, span all pairs of functions on the $r$ labels. The same is true after restricting the row combinations in $d$ to a given subspace of codimension $e$ if $e+2\le \lfloor(p-11)/3\rfloor$ and $24q(1+e)$ powers are used. A finite collection of such subspaces can use the same $g_1,g_2$.

**Proof.** For $4\le d\le p-5$ and $g=Y^a$ the exponent selected by (1) after interchanging $p,q$ is
$$
       J=r-(qd+1-p+a)=p(q+1-d)+(p-q)d-a .
$$
In this range $J$ is within the interior blocks, except that a multiple of $p$ gives zero. Thus after removal of a common sign depending on $d$ and a common nonzero label scalar, the row is
$$
           V^{qd+1-p+a}\,b_{d,a},\qquad
 b_{d,a}=\begin{cases}
  0 &p\mid (p-q)d-a,\\
  (-1)^{\lfloor((p-q)d-a)/p\rfloor}&\text{otherwise}.
 \end{cases}                                                       \tag{6}
$$
The scalar may be taken constant since $V^r$ is fixed.

Take $g_1=Y^p$ and let $g_2$ have one monomial $Y^{a_h}$ for each $h=6,9,12,\ldots$ up through $p-5$, where
$$
 a_h=h\quad(p=q+1),\qquad a_h=p-h\quad(p=q-1).
$$
The normalized coefficients $b_{d,p}$ are constant nonzero. Subtract the row of $d=h-1$ shifted by $q$ powers from the row of $d=h$. This kills the first polynomial. In the second, only $a_h$ changes its normalized coefficient, since the other selected crossings are at distance at least three. Thus we obtain pure monomials in the second channel starting at $qh+1-p+a_h$ with at least $23q$ consecutive shifts. These start points differ by $3p$ and cover a full cycle after adding the shifts. Explicitly the first start is at most $6q+1$, the last at least $q(p-7)+1-p$, and the last shifted power exceeds the first plus $r-1$. Having the full second channel, (6) with $a=p$ supplies the first by consecutive starts spaced $q$ apart. This proves the unrestricted assertion by openness.

At any fixed nonzero label the map $g\mapsto (L_d(g;V))_d$ has rank at least $\lfloor(p-11)/3\rfloor$. Indeed take just the monomials at the separated $a_h$ above, dividing rows by the power at that label before differencing, so the same differences isolate each column. The restriction of the rows to a subspace of codimension $e$ lowers this rank by at most $e$. Consequently two general polynomials give rank two at each label, even after restriction. These and the unrestricted rank condition are nonempty open conditions and may be imposed simultaneously for the finite list.

In the first $24q$ shifts restriction loses at most $24qe$ dimensions. Each further shift increases the dimension by at least one until the space is full. Indeed if it stops increasing it is invariant under multiplication by $V$, hence under the individual label projections by interpolation, and must be full by the rank-two property at each label. This proves the stated bound. Any consecutive interval of the required length works by common monomial scaling.
