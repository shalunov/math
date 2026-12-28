# Lifting the unequal-degree rows through second order

Use [unequal-graph.md](unequal-graph.md) with $10\le A\le(q-10)/2$. Put $h=\lfloor q/2\rfloor$. We construct a transverse formal deformation of the graph at the cyclic data on which $B=a-qA$ rows lift. After taking further limits in parameters of the transverse direction, these rows contain the coordinate tests
$$
                \gamma_{d,j},\quad 0\le d<p,\qquad
         j\in\mathcal I=\{0,\ldots,h-A-1\}\cup\{h,\ldots,c-5\}.      \tag{1}
$$
Here $\gamma_{d,j}$ denotes the covector selecting $w_{d,j}$ at zero, so its scalar on the primary section is $t^{-pj+d}$. The transverse direction can be taken along the opposite graph. Higher-order coefficients can be chosen generally within that graph. The lifting works also with additional formal parameters along the exact graph, before specializing them back to the cyclic point. This last property is important for using the calculation on both sides simultaneously.

## First-order bounds

As in [graph-rows.md](graph-rows.md) compute $\operatorname{Hom}(U,F)$ by a kernel of paired evaluation, with $\operatorname{Hom}(F,U)$ the dual of the cokernel. Its dimension on the graph near the cyclic point is $q(A-1)-1$. The reverse columns at the graph are $y^\ell R(y)$ in components $k=1,\ldots,q-1$, $1\le\ell\le A-1$, and component zero, $1\le\ell\le A-2$.

At the cyclic point the residue test (7) of that note uses $Y^{j'+\ell+qd'}$ with $-pj'+d'=-pj+d-k$, $0\le d'<p$. In component zero include the two powers $-pj+d$ and $-pj+d-q$, the latter with factor $l_0^{-q}Y$. For $p=q+1$ take derivative $b(Y)=Y^{-h}$ of $x^p-y$. This is allowed along the opposite graph since the derivative of $y^{-pq}-y$ at each cyclic root is $-r$. In components $k>0$ the equations select $d=k$ and $j=h-\ell$. In component zero the first term selects $d=0,j=h-\ell$ and the second $d=q,j=h-\ell-1$. All the equations are independent. Indeed these displayed indices are in the support (2) of [unequal-graph.md](unequal-graph.md), with no wraparound in the Fourier exponents, and each equation has its own pivot in the first term. This gives full first-order rank on the reverse columns. The usual unit-minor splitting and division by the transverse parameter lift all the rows (1).

For the remainder suppose $p=q-1$. Now the first derivative on the reverse columns has kernel of dimension at least $A-4$ **at every nearby graph**, for any transverse direction. To prove this use the gluing computation after (9) of [graph-rows.md](graph-rows.md). The component rows of the normalized morphism through the quotient, summed with weights $(-y)^j$ over its $c$ blocks, are obtained from a single row $b_0$ of length $p$. With
$$
         M_y=L_*\operatorname{diag}(-y,1,\ldots,1)R_*^{-1}
$$
they are $l_0^{-k}b_0 M_y^k$ in components $1\le k\le p$ and $b_0(1+\mu y M_y^{p+1})$ in component zero, where $\mu$ is the nonzero cyclic gluing parameter divided by $l_0^q$. In fact these are the recursion in the quotient rows, with the last top row multiplied by $y$. The matrices $L_*,R_*$ are the common invertible endpoint matrices of that computation. At a mark the derivative of the graph column has value $(-y)^j y^\ell$ times the same displacement in each block $j$. The paired functional therefore uses these summed rows on a common column: division by the marked polynomial in the quotient has the same residue vector on the indicated branch in every block. No other variation contributes, since the reverse columns vanish at both endpoints and lift to the ambient bundle for arbitrary gluings.

Write $\chi_y(T)=T^p+\cdots+a_0(y)$ for the characteristic polynomial of $M_y$. Every coefficient is affine in $y$ by the rank-one dependence, and $a_0(y)$ is a nonzero multiple of $y$. The polynomial
$$
             (1+\mu y a_0(y)T)\chi_y(T)
       = a_0(y)(1+\mu y T^{p+1})+\sum_{k=1}^p b_k(y)T^k
$$
has $\deg b_k\le3$. By Cayley–Hamilton it gives a relation among the displayed rows, after adjusting by the nonzero powers of $l_0$. Multiply by $y^\ell$ for $1\le\ell\le A-4$. These give $A-4$ independent combinations of the reverse columns killed by the derivative, using the nonzero coefficient in component zero. This proves the bound.

## Necessary conditions in endpoint coordinates

Use the normalization $F_0$ of [unequal-graph.md](unequal-graph.md). Near the cyclic point it has $a+A$ sections and surjective evaluation at each endpoint by the opposite-graph calculation at $Z=1+y^r$, with constant nonzero coordinate rescalings as below. Write their endpoint pairs as $(v,Pv+I s)$ using $s\in k^A$. Choose the last $A$ sections with zero first endpoint. Their second endpoints are the columns of $I$. Divide these sections by $y$ to get sections with zero second endpoint, and denote their first endpoints by the columns of $J$. These choices can be made in families.

For every $\alpha:F\to U$, its first component $\gamma$ at zero annihilates the columns of
$$
         I,PI,\ldots,P^{p-1}I,\qquad
                        H=J-\mu P^pI.                             \tag{2}
$$
Indeed in each of the last $p$ components the normalized composition on a section is constant. The descent equation at infinity successively gives row $l_0^{-k}\gamma P^{k-1}$ there and hence annihilation of $I$ by that row. The first component is linear, so evaluation at infinity on a section vanishing at zero agrees with evaluation at zero on the section divided by $y$. This gives $H$. These necessary conditions hold over dual numbers too.

The map to $\gamma$ is injective at the cyclic point and along the graph near it by (2) of [unequal-graph.md](unequal-graph.md) and openness. Thus the matrix (2) here has rank at most $q+1=p+2$ on the graph. We will find this rank at the cyclic point, and first-order rank $p(A-1)+2$ after removing these units. This latter number is the upper bound at all nearby graph points by the preceding calculation. Indeed every element in the kernel of the dual first derivative of evaluation lifts as a Hom row over dual numbers, hence satisfies (2) through first order. To justify the lifting assertion, split off the unit block of evaluation and use the first derivative on its zero block. The dual kernel is exactly the set of dual rows lifting to first order. Its interpretation as Hom uses the same residue duality in families: ambient evaluation has locally free source and target with zero ambient $H^1$, so the dual complex gives the Hom kernel also over dual numbers.

## A transverse calculation on the opposite graph

For this calculation rescale the output coordinate by a constant so that the marked polynomial at the origin of the deformation is $1+y^r$, maintaining $x=y^{-q}$ by the reciprocal power scaling of the input. This is just a diagonal change of the coordinates of $W$ and the line and target frames. In particular it preserves the individual coordinate row lines. Use
$$
     Z(y)=1+y^r+\epsilon\sum_{d,k} F_{d,k}y^{q(p-d+1)-k},
                 \qquad 2\le d\le p-1,\quad 0\le k<q ,
$$
and take a sparse array with one main entry $F_{2,h}=1$ and the following additional entries:
$$
     F_{d_\ell,k_\ell}=\nu b_\ell,\qquad
     d_\ell=2\ell,\quad k_\ell=c-h+\ell-4,\qquad 3\le\ell\le A-2 .     \tag{3}
$$
The $b_\ell$ are separate parameters. All used $k$ are positive and at most $h<c-1$. These degrees of $Z$ lie in the middle range of the opposite-graph calculation.

Let $e_{d,j}$ be the vector in $W$ of the specified coordinate. Use the shift $S$ sending $e_{d,j}$ to $e_{d+1,j}$ if $d<p-1$, and $e_{p-1,j}$ to $e_{0,j-1}$, ending with $S e_{0,-1}=0$. Out-of-range coordinates in sums below are zero. Equation (3) of [opposite-graph.md](opposite-graph.md) with the unequal substitutions gives
$$
\begin{aligned}
 P&=-S+\epsilon C,\qquad
 v_i=\sum F_{d,k} e_{d,k-i},\\
 I_i&=\epsilon v_i+[i=A]e_{0,c-1},\\
 J_i&=\epsilon\sum F_{d,k} e_{d-1,k-i+1}+[i=1]e_{0,-1},\\
 C e_{0,j}&=\sum F_{d,k} e_{d,j+k+1},\\
 C e_{p-1,j}&=-\sum F_{d,k} e_{d,j+k-q},
\end{aligned}                                                       \tag{4}
$$
with $C$ zero on other basis vectors. Here $1\le i\le A$. The formula for $J_i$ also follows directly by taking the coefficient of $y$ in the section with $v=0,s=e_i$: the quotient polynomials in block $j$ have only the coefficient at $j+i$ present when $j+i<q$.

At order zero in (2) the $p$ columns from $I_A$ and its first $p-1$ shifts, together with $H_1,H_A$, span the last block $j=c-1$ and the two vectors $e_{0,-1},e_{0,c-2}$. In particular the rank is $p+2$. At order one, divide the $p$ columns from each $I_i$, $i<A$, by $\epsilon$ and do the same for $H_2,H_{A-1}$. They supply $p(A-1)+2$ independent columns modulo the preceding ones, as is seen at $\nu=0$. In fact the shifts of $v_i=e_{2,h-i}$ fill the coordinates $d\ge2$ at $j=h-i$ and $d=0,1$ at $j=h-i-1$. The two extra columns add $e_{1,h-1}$ and $e_{2,h-A}$ respectively after subtracting previously available vectors. Here and in (2) the gluing scalar can vary, and only its nonzero constant term matters.

For $3\le i\le A-2$ take the remaining columns in the form
$$
         H_i-(-1)^{p-1}P^{p-1}I_{i-2}+\mu(-1)^p I_{i+1}.
$$
They vanish modulo $\epsilon^2$ by (4). After division, their leading coefficients are
$$
     \sum_{g=0}^{p-2} S^g C S^{p-2-g}v_{i-2}
        +\mu(-1)^p\sum_{g=0}^{p-1} S^g C S^{p-1-g}v_i.             \tag{5}
$$
Both sums vanish at $\nu=0$. Indeed pairing the main entry of $F$ with itself, the potential target block from $C e_{0,j}$ is $2h-i+2$ or $2h-i$ respectively, between $c$ and $q-1$. The other potential block is that index minus $q$ and is negative.

Divide (5) by $\nu$ and let $\nu\to0$. Only mixed terms between the main entry and one of (3) remain. We describe the terms needed modulo $j=c-1$. In the first sum the mixed term with index $\ell$ has potential block $c-2+\ell-i$, in the second $c-4+\ell-i$. The blocks obtained by subtracting $q$ are negative. Indeed starting with $e_{d,j}$, the shift reaches $e_{0,j-1}$ after $p-d$ steps. Application of $C$ then gives the other index $d'$ at block $j+k'$, and the remaining shifts add $d-2$ or $d-1$ to $d'$ respectively. There is no further wrap because $d+d'$ for a mixed pair is at most $2A-2$. The other possible action at $e_{p-1,j}$ gives the block lowered by $q$. For the displayed terms near the last blocks both orders of the pair occur, so the coefficient is $2b_\ell$ or $2\mu(-1)^p b_\ell$, respectively. Terms with an invalid starting index may simply be omitted.

Finally let larger $\ell$ dominate successively, for instance $b_\ell=w^\ell$, $w\to\infty$, and take the highest remaining coefficient of each column modulo the earlier columns. In the second sum the largest usable $\ell$ is $i+2$ for $i\le A-4$, while in the first it is $i$. Thus for $3\le i\le A-4$ we obtain
$$
                           e_{d_{i+2}+1,c-2}
$$
up to nonzero scalars. For $i=A-3$ we get $e_{d_{A-2}+1,c-3}$, and for $i=A-2$ a combination of $e_{d_{A-2},c-2}$ and $e_{d_{A-2}+1,c-4}$ with nonzero coefficients. The two orders mentioned above are indeed present for these leading terms since $h-i\ge0$ and $c-h\ge5$. These vectors are independent modulo the earlier ones, using the distinct even indices $d_\ell$. This gives all $A-4$ further columns. All limiting constraint vectors are outside the blocks in (1).

## Why the limiting rows lift

The total column count in (2) is $qA$. The calculation proves full column rank generically and attains the upper bounds for the first two ranks. Over the local parameter base split off the unit minor on the graph, divide the remaining block by the transverse parameter, split off the unit minor of the indicated first-order rank and divide what remains once more. Both divisions are valid over additional parameters along the graph because the two ranks on the graph are bounded above as proved earlier and are attained here. The last block now has full column rank at the specified direction, so the annihilator rows lift over the local base. The extra limits in (3)–(5) are iterated limits of their subspaces. They were computed by exhibiting a full basis of independent limiting constraint vectors, so their annihilators contain (1) in the limit.

On the general fiber (2) gives exactly the Hom rows. Indeed injectivity of the map to $\gamma$ persists in the sense that no morphism with zero row can occur near the cyclic point, by semicontinuity applied to the linear equations with that extra condition. Riemann–Roch gives at least $a-qA$ Hom rows and the constraint matrix gives exactly this upper bound. The rows lift as actual morphisms: a linear system for the morphisms with their node row prescribed has injective homogeneous system at the cyclic point, so a unit minor determines the solution regularly whenever it exists generically. The same arguments apply to arbitrary changes in the opposite-graph path of order at least three.

Finally, the two independent transverse parameters can be realized at once. Prescribe $X^p-Y$ along the first chosen opposite-graph path and $Y^{-q}-X$ along the second, in each case as a function only of its own parameter. The Jacobian in $X,Y$ is invertible at each cyclic pair. On either coordinate axis the path thus obtained is exactly the prescribed one, and all the lifts just proved allow the other parameter along the graph. This proves the claim.
