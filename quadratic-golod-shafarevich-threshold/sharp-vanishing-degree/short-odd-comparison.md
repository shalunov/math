# A shorter unequal comparison with a single high evaluation

This is an auxiliary full-rank theorem for the [homogeneous deformation](comparison.md). It works over algebraically closed fields of arbitrary characteristic. It is designed for a one-degree bound with smaller odd generator counts than in [one-step.md](one-step.md).

Let $p=q+1,\ q\ge12,\ r=pq+1$. The two comparison slopes are
$$
                 p+\frac1{q-A},\qquad q+\frac1{p-B}.
$$
Assume $2\le A<q/2$, $2\le B<p/2$, and either $B=2,4$ or $p\ge32,\ 5\le B\le(p-10)/2$. Define
$$
 H=A-1,\quad H'=B-1,\quad Z=\max(H,H'),\qquad L=q-2A.
$$
If $B=2,4$ use $I=W=p-2B-1$. Otherwise put $I=p-2B-4$ and $W=p-\lfloor p/2\rfloor-B-4$. Set $w=\min(W,I-Z)$ and assume
$$
       (2p+q+2)A\le r-2q-1,\qquad
       L\ge H+1,\qquad w\ge5,\qquad L+w-1\ge13 .                   \tag{1}
$$

**Theorem.** The small derivative of [comparison.md](comparison.md) at these slopes is injective for general smooth data and a single physical endomorphism. Its source dimension is $rAB$.

Use the formal scheme, cyclic chart and Fourier coefficient convention of [integral-cyclic.md](integral-cyclic.md) and [integral-graphs.md](integral-graphs.md). Keep the primary and high section coordinates, projections and order of graph limits of [unequal-separation.md](unequal-separation.md). We give the changes and numerical checks needed in these shorter ranges.

## Available blocks on the two sides

The cyclic primary and high formulas (1) of [unequal-graph.md](unequal-graph.md) and the graph row description there hold for both parameters down to 2. Indeed the primary recurrence still has one free value in addition to the $A-1$ powers or $B-1$ powers. The support calculation compares the extreme coefficient ratio proportional to $y^A$ or $y^B$ with the linear component multiplier, hence needs only the inequalities $A,B>1$. The reverse graph maps in nonzero components have exponents $1,\ldots,A-1$ and in component zero $1,\ldots,A-2$, likewise for $B$. An empty last range is allowed. These maps give the same dimension bound by Riemann–Roch. The quotient and residue formulas use polynomial identities valid in these degrees.

On the left we can retain **all** $p$ rows of each block
$$
                             0\le j<L .
$$
In the first-order calculation of [unequal-lift.md](unequal-lift.md) put $c=q-A$ and take $h=c-1$ in $b(Y)=Y^{-h}$. In component $1\le k<q$ the pivots have $d=k,\ j=h-\ell$ for $1\le\ell\le A-1$. In component zero the selected rows have $d=0,\ j=h-\ell$ and $d=q,\ j=h-\ell-1$ for $1\le\ell\le A-2$. All these indices lie between $L$ and $c-2$, within support (2) of the graph note. For clarity the residue selects $j'+\ell+qd'=h\bmod r$ with $-pj'+d'=-pj+d-k$ and $0\le d'<p$. Here $0\le j'\le c-1$ on the indicated support, including a wrap when $d<k$. The first component has the stated extra term with one more power of $Y$ and $k=q$. There is no further wrap in selecting the residue, since $j'+\ell$ (including the extra power in its case) is between $1$ and $q-2$ and $qd'\le q^2$. Thus all equations have independent pivots outside the retained rows. Split the pivot minor and divide by the transverse parameter as in the lifting note.

For the right side use its notation with local smaller degree $P_0=q$ and larger degree $Q_0=p=P_0+1$, and $c=Q_0-B$. If $B\ge5$ take exactly blocks (1) of that lifting note, with $h=\lfloor Q_0/2\rfloor$. Their count is $I$ with final consecutive part of size $W$. To check the lower bounds when $5\le B<10$, the first-order pivots $H_2,H_{B-1}$ there are distinct and $c-h\ge5$. In (3) of that proof $3\le\ell\le B-2$, so $2\ell+2<P_0$ and $0<c-h+\ell-4\le h-1$. The terms of order two in (5) and their reductions apply with the same inequalities. At $B=5$ only the final combination at $i=B-2$ is used, and at $B=6$ only that combination and the vector for $i=B-3$ are used. For [characteristic two](binary-lift.md) one has $k_*=\lfloor(c+1)/2\rfloor\le h-2$, $2\max d_k\le B+4<P_0$ and $k_i\ge i$ for $3\le i\le B-2$. Thus the square pivots there work down to $B=5$. For larger $B$ the same inequalities suffice, with no need for $P_0\ge100$.

For $B=2,4$ take just the main entry $F_{2,h}=1$ of the lifting note with $h=c-1$. In its endpoint constraint matrix (2) the unit columns span the final block $c-1$ and the two coordinates $e_{0,-1},e_{0,c-2}$. At order one the $P_0$ shifts of each $v_i=e_{2,h-i}$ for $1\le i<B$ fill components at least 2 in block $h-i$ and components 0 and 1 in block $h-i-1$. They are independent modulo the unit block. For $B=4$ the two extra columns $H_2,H_3$ add $e_{1,h-1},e_{2,h-4}$ modulo the preceding ones, by formula (4) of the lifting note. For $B=2$ there are no extra columns. These counts give $Q_0 B$ columns altogether. All pivots avoid $0\le j<p-2B-1$ in block indices. The coefficient $F_{2,h}$ is in the allowed middle range, and the endpoint substitution uses only $0<h<Q_0$. This proves the lift of these $I$ consecutive blocks. Only one division after the unit minor is needed, since full rank is attained at first order. As in that note the rank on the graph is bounded above by the computed unit rank by the reverse Hom calculation.

All these lifts are simultaneous in the two graph parameters by [integral-graphs.md](integral-graphs.md). In the paragraphs below an average is coefficient extraction at the finite cyclic scheme. Powers of a label parameter modulo its monic $r$-th power equation give a basis, even in characteristics dividing $r$.

## High columns

Take the physical endomorphism (3) of [unequal-separation.md](unequal-separation.md), with $Z$ nonzero evaluation points and the term at zero. Each coordinate on the right has $I$ available monomials, hence the $Z$ evaluation spaces are independent at general points by the monomial rank argument of that note. Keep its projection modulo these spaces. The last $w$ consecutive right blocks are available in the limit as the evaluation points go to zero. Indeed at least $Z$ earlier exponents are available for the vanishing corrections.

For the unprojected right high group on the exact right graph, (1) and [integral-graphs.md](integral-graphs.md) supply $T=p+1$ ordinary left moments, separately in each of the $A$ coordinates. As in the separation proof make the cyclic and uniform collision limits and then take the line gluing to infinity. Use $H'$ distinct nonzero evaluation points $z=\epsilon b_h$ and output $g(Y)=Y^q$ at each, with the other outputs zero for this test. The right factors in (2) of [odd-moments.md](odd-moments.md), after dividing the row $d=0$ by $z$, now have leading powers of $U=-1/u$ up to nonzero constants
$$
                 q-1,\qquad pd+q\quad (1\le d<q).
$$
Indeed at $d=0$ the boundary term of order one occurs, while at positive $d$ the exponents $pd+q=q(d+1)+d$ are interior, including $d=q-1$. The cyclic gaps between starts are at most $p+1$, since the last is $r-2$. Their shifts by $0,\ldots,p$ cover every residue modulo $r$.

For precision about the common high polynomials, each shifted divided row has the form $R(z)=R_0+z R_1+\cdots$ in the label algebra. Its tests are
$$
           \sum_{\ell=1}^{H'} z^\ell \Lambda_\ell(R(z))
$$
for unknown functionals $\Lambda_\ell$ in a fixed one of the $A$ coordinates. Interpolation at $\epsilon b_h$, dividing out the corresponding powers of $\epsilon$ and taking the limit, gives the first $H'$ positive coefficients. These are triangular equations with diagonal $\Lambda_\ell(R_0)$. The coverage just proved gives all the coefficients successively, hence full rank. This uses only a single evaluation per right high coordinate.

For the projected left high group take the primary output $g_0(Y)=Y$ at zero with its separate scaling, and impose differences between neighboring block pairs $(j,j')$ and $(j+1,j'+1)$ to annihilate the primary-primary columns. These are precisely the differences of the separation note with $p-q=1$. Use $0\le j<L-1$ and the first three of the last four consecutive right blocks for $j'$. Correction at the nonzero high points may be made before the limit, with translated corrections on the neighboring right blocks. Among the exponents preceding these last four, at least $I-5\ge Z$ have the next exponent available, since at most one gap intervenes and the last four have a predecessor in their interval. Thus the monomial evaluation solve applies and all corrections disappear in the limit.

Use $H$ nonzero outputs at distinct points $\epsilon b_h$ for this test. After the limits and scaling of the separation proof the left entries at point $h$ are $b_h^j L_d(g;V)$ up to units on rows and common factors on labels, in the notation of (5) of the moments note. The right entries give $3q$ consecutive shifts. Take $g=Y^{p+1}$ at all the used points. By the Fourier identity the selected exponent in $P_p(t)P_q(-t^p)$ is
$$
                       J=pq-1-qd.
$$
For $0\le d<p$ it is interior precisely for $d=0,2,3,\ldots,p-2$. Thus the nonzero rows give powers of $V$ starting at $qd$ up to a common shift and unit scalars. The gaps are at most $2q+1$. The $3q$ shifts therefore give all label coordinates. The exponents $0\le j<L-1$ separate the $H$ points by $L-1\ge H$. This proves the projected high rank.

As in the separation proof, the two high checks use limits to prove separate open conditions on a common space of outputs and evaluation points. No second endomorphism is used in the actual deformation.

## Thirteen translates of the primary rows

Use the notation and identities (1)–(9) of [unequal-primary.md](unequal-primary.md), with $s=1$. The following details give the shorter ranges. The formulas (5)–(7) and the congruence check following (7) there are unchanged for $q\ge12$. For example the possible integers in (7) still have $j=0,1,2$ by its displayed ranges, and in the $m=w-1$ case $w-4>2$. For $2\le d\le q-1$ the two Fourier progressions start as soon as $D=d-b\ge2$ in its (5), and for $2\le e\le q-3$ as soon as $E=e-b\ge2$ in its (6). Thus the error bounds $O(h^{d-3}),O(h^{e-3})$ in (2) there apply. The leading terms in (4) there apply on the left already at $3\le d\le q-1$ and on the right at $4\le e\le q-3$, since the respective orders are $-1$ and $0$. The rough bound $O(h^{-3})$ applies to $A_0,A_1,A_2,B_1$ as all the wraps equal one there.

The available block translations number $L+w-1\ge13$ consecutively. Remove a common invertible label factor to number thirteen of them by $j=0,\ldots,12$, meaning multiplication by $v^{qj}$. Three lists of leading powers are available.

* For $4\le d\le q-1,\ 1\le e\le q-4$ we get
  $q(d+1+j)+1+e$ for $[e>1]\le j\le12$. At $e=1$ use the direct row, since the right term has order at least $d-3>0$. Otherwise subtract the next row times $\lambda_R^{-1}$, using translation $j-1$. The right remainder is of order at least $d+e-3>e-1$ and the next left term also has higher order than $e-1$.
* For $0\le d\le2,\ 4+d\le e\le q-3$ use the direct row for all $j$ to get $q(e+j)-pd$. Indeed the right term has order $d$ and the left has order at least $e-3>d$.
* For $4\le e\le q-4$ formula (9) there gives $q(e+2+j)+1$ for $1\le j\le11$. The left remainder has order at least $e+q-4>q-2$ and all three right leading orders are as in that proof. The two neighboring translates used are available.

These lists cover all powers modulo $r$. Write a power as $qk+b$ with $0\le b<q$. For $2\le b\le q-3$ the first list contains $6\le k\le q+12$. For $b=0,q-1,q-2$ the second list contains respectively $[4,q+9],[3,q+7],[3,q+6]$. For $b=1$ the last list contains $[7,q+9]$. Thus to cover $5\le k\le q+6$ we need at most $k=5$ for $2\le b\le q-3$ and $k=5,6$ for $b=1$. Use $(k+p,b+1)$ instead, since $pq+1=r$. Those indices are present. This covers more than a whole period, proving primary rank in every characteristic.

## Conclusion

The primary check uses only the limiting rows after the right projection, while the high rows just constructed annihilate the primary columns before taking the last limit. Thus the projected rank and then the full rank follow by the two steps of the separation proof. The smooth lifting, ordinary dimensions and homogeneous derivative transfer are as in [all-characteristic-density.md](all-characteristic-density.md). In particular $A,B$ are the two line section dimensions, and (1) gives positive complementary row dimensions. The auxiliary slope inputs are admissible by numerator less than $r$, and both one-step slopes are strictly inside their indicated intervals by $A<q/2,\ B<p/2$ and positivity of the complementary dimensions. This proves the theorem.
