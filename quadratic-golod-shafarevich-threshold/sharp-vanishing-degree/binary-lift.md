# The missing second-order columns in characteristic two

This completes the transverse lifting calculation of [unequal-lift.md](unequal-lift.md) for $p=q-1$ in characteristic two. Assume $p,q\ge100$ and $10\le A\le(q-10)/2$. Put $h=\lfloor q/2\rfloor$ and $c=q-A$. We prove exactly the row assertion (1) of that note, including liftability with extra formal parameters along the graph. Use the finite-scheme and residue conventions of [integral-graphs.md](integral-graphs.md).

The first-order upper bound along the graph uses Cayley–Hamilton and holds unchanged. Use the opposite-graph polynomial, the constraints (2), the expansion (4) and the two terms of (5) in [unequal-lift.md](unequal-lift.md). All the endpoint formulas make sense in characteristic two. We specify a new sparse array because the two orders of a mixed term add to zero in this characteristic.

Let
$$
  k_i=\left\lfloor\frac{c-2+i}{2}\right\rfloor\quad (3\le i\le A-2),
  \qquad k_*=\left\lfloor\frac{c+1}2\right\rfloor,\qquad
  \mathcal K=\{k_*,k_*+1,\ldots,h-2\}.
$$
The $k_i$ run through $\mathcal K$, with repetitions allowed. For $k\in\mathcal K$ put $d_k=3+k-k_*$. Take
$$
             F_{2,h}=1,\qquad F_{d_k,k}=\nu b_k,\qquad b_k=w^k,
                                                                 \tag{1}
$$
all other entries zero. Here $\nu$ and $w$ are independent auxiliary parameters. The number of different $k$ is at most $\lceil(A-3)/2\rceil$, so $2\max d_k\le A+4<p$. All entries lie in the allowed middle coefficients. At $\nu=0$ the zero-order and first-order ranks in the original calculation are attained by the same pivots. Explicitly the zero-order subspace contains the entire last block $j=c-1$ and $e_{0,-1},e_{0,c-2}$. The columns $S^a v_i$, $0\le a<p,\ 1\le i<A$, fill $d\ge2$ at $j=h-i$ and $d=0,1$ at $j=h-i-1$. The two additional first-order columns give $e_{1,h-1}$ and $e_{2,h-A}$ modulo the others. These ranks persist for general $\nu$. All these limiting pivots are outside the coordinate blocks
$$
                      [0,h-A-1]\ \cup\ [h,c-5].                  \tag{2}
$$

## The quadratic terms

The remaining $A-4$ leading constraint columns after division by the square of the graph parameter are, in characteristic two,
$$
 V_i=\sum_{g=0}^{p-2} S^g C S^{p-2-g}v_{i-2}
         +\mu\sum_{g=0}^{p-1} S^g C S^{p-1-g}v_i ,
                     \qquad 3\le i\le A-2 .                       \tag{3}
$$
Here $\mu$ denotes the nonzero constant term of the gluing factor in (2) of the lifting note. For clarity, $v_t=\sum F_{d,k}e_{d,k-t}$, $S$ increases $d$ with wrap to $d=0$ in block one lower, and $C$ acts only at $d=0,p-1$, with outputs respectively $\sum F_{d,k}e_{d,j+k+1}$ and $\sum F_{d,k}e_{d,j+k-q}$. Negative block indices are absent except for $e_{0,-1}$, on which $S=0$. The latter vector is allowed as an input to $C$. The cancellation of the terms of order one giving (3) still holds when $k<i$: $S^{p-1}e_{d,k-i+2}=e_{d-1,k-i+1}$ and $S^p e_{d,k-i}=e_{d,k-i-1}$ with these conventions, for $d\ge2$.

Index the two sums by $\Delta=2,0$ respectively. For ordered entries $(d,k),(d',k')$ the starting vector exists exactly when $k\ge i-\Delta$. After $p-d$ shifts it reaches $e_{0,k-i+\Delta-1}$. Applying $C$ there and completing the shifts gives respectively
$$
            e_{d+d'-2,k+k'-i+2},\qquad
            e_{d+d'-1,k+k'-i},                                   \tag{4}
$$
provided the indicated output block exists. There is no further wrap since $d+d'<p$. The earlier possible action of $C$ at component $p-1$ has block $k+k'-i+\Delta-q<0$, hence gives zero. This proves the complete rule (4), with the product of the two array entries and the factor $\mu$ in the second sum.

Whenever both orders of a mixed pair exist they cancel. If just one exists, one of $k,k'$ is strictly less than $i-\Delta$. Thus the block $j=k+k'-i+\Delta$ satisfies
$$
                       h-A+1\le j\le h-1 .
$$
Indeed $j\ge 2k_*-A+2\ge c-A+2$ and $c\ge h+5$. All component indices in (4) are at least two. Such contributions are in the coordinate space
$$
             D=\langle e_{d,j}:d\ge2,\ h-A+1\le j\le h-1\rangle
$$
filled by first-order pivots at $\nu=0$.

One must account for the variation of those pivots before dividing by $\nu^2$. The main entry squared has block $2h-i+\Delta\ge c$ and vanishes. Every term of order $\nu$ is a mixed term between the main entry and one $k\in\mathcal K$. For an uncancelled term in component $d_0$ and block $j=h+k-i+\Delta$, subtract its scalar times the available column $S^{d_0-2}v_{h-j}$. At $\nu=0$ the column is exactly $e_{d_0,j}$. Its linear corrections from $k'\in\mathcal K$ have block
$$
                    j+k'-h=k+k'-i+\Delta
$$
between $h-A+1$ and $h-1$. Their component $d_{k'}+d_0-2$ is at least two and strictly below $p$ by the same bound on $\max d_k$. Thus all corrections after subtraction and division by $\nu^2$ belong to $D$ at $\nu=0$. Mixed terms already of order $\nu^2$ obey the same containment or cancel. We can therefore take the indicated division and limit modulo the earlier columns. Only squares of entries from $\mathcal K$ matter.

For each $i$, the term $k=k_i$ has $k_i\ge i$ and second block $2k_i-i$ equal to $c-2$ or $c-3$. Its first block is $c$ or $c-1$, absent or already removed. Every larger $k$ has both blocks at least $c-1$. Let $w\to\infty$ after the previous limit and use the leading remaining coefficient of each column. By (1) and (4) it is
$$
                              \mu e_{2d_{k_i}-1,\,2k_i-i}.
$$
They are independent modulo all preceding columns. Different $k$ give different components, and a repeated $k$ gives different blocks for its two occurrences. These components are positive, and both blocks lie above $h-1$ and outside (2).

We have now obtained all the constraint columns with the prescribed first two ranks and with limiting span disjoint from the rows in (2) under the coordinate pairing. The two unit-minor splittings, transverse divisions and lift from endpoint rows to morphisms in the last section of [unequal-lift.md](unequal-lift.md) apply verbatim. The two graph directions and arbitrary higher terms are realized by [integral-graphs.md](integral-graphs.md). This proves the stated lift in characteristic two.
