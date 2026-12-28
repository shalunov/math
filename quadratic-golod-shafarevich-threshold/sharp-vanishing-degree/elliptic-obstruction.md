# A lower bound specific to elliptic point pairs

This explains several gaps in the sufficient construction. It is **not** a lower bound on arbitrary quadratic relation spaces. Work over an algebraically closed field. Take a smooth elliptic curve $E$, a degree-$n$ line bundle $L$ and $n\ge4$. Use a set $Z\subset E^2$ of $r=\lfloor n^2/4\rfloor+1$ distinct point pairs and impose the tensors
$$
                \operatorname{ev}_x\otimes\operatorname{ev}_y
                \quad ((x,y)\in Z)
$$
on $H^0(L)^*$. Both positions use the **same** embedding of $E$.

Write $D=D(n)$ as in [boundary.md](boundary.md) and put $B_t=t\lceil(D+1)/t\rceil-1$.

**Theorem.** Every such algebra satisfies $\nu(A)\ge B_2$ for even $n$ and $\nu(A)\ge B_3$ for odd $n$. If $Z$ is a translate of a cyclic subgroup of order $r$ and the characteristic is prime to $r$ or zero, there is the stronger bound
$$
                           \nu(A)\ge B_{t(n)}
$$
with $t(n)$ as in [density.md](density.md). In particular the cyclic construction has exactly that degree for general parameters outside a density-zero set of $n$, by the upper bound there. Even for arbitrary point pairs on the same elliptic embedding it is impossible to reach $D$ if $n$ is even and $D$ is even, or if $n$ is odd and $D\not\equiv2\bmod3$.

## Sections on a block

By tensor product of sections, $A_k^*$ is the space of sections of $L^{\boxtimes k}$ vanishing on $Z$ in every adjacent pair of variables, with the other variables free. We construct such sections by multiplying sections on disjoint consecutive blocks by sections at the joins.

Here is a dimension bound with the end bundles changed. Write $c_i$ for the recurrence in [boundary.md](boundary.md). In a block of length $h\ge2$, use the line $L$ at internal sites, and at the two ends bundles of ranks $u,v$ with dimensions of sections $u(n-b),v(n-c)$. Impose the same adjacent vanishing inside the block. Dividing the dimension by $uv$, the formal lower-bound expression is
$$
                   c_h-(b+c)c_{h-1}+bc\,c_{h-2}.              \tag{1}
$$
It is valid when the consecutive initial expressions $c_i-bc_{i-1}$ for $1\le i<h$ are positive and (1) is positive. Indeed append one site at a time. The new evaluation has image in the preceding block shortened by one further site tensored with the two endpoint fibers, separately at each of the $r$ pairs. Thus for dimensions normalized by the product of site ranks the next term is at least the current site's sections per rank times the previous term, minus $r$ times the term before that. The normalized initial terms are $1,n-b$. The ratios are bounded below inductively by the corresponding formal ratios since $x\mapsto n-r/x$ is increasing for $x>0$. At the last step replace $n$ by $n-c$. This proves (1). A single changed end can be put first by counting from that side.

Let $t$ be the desired value in the theorem and $j=\lfloor\pi/(t\theta)\rfloor$, with $\theta$ as in [boundary.md](boundary.md). Set $m=n/2$ and
$$
        a=m+\sqrt{r-m^2}\,\cot(\pi/t).
$$
We have $B_t=t(j+1)-1$ and
$$
 \rho=\frac{c_j}{c_{j-1}}=
 m+\sqrt{r-m^2}\,\cot(j\theta)>a.                             \tag{2}
$$
Indeed $j\theta<\pi/t$ strictly by irrationality, and all earlier ratios are larger. In particular the required initial expressions for (1) will be positive since the reductions $b,c$ used below are at most $a$.

## Sections at the joins

For positive integers $p,q$ with $pq=r-1$, there are line bundles $P,Q$ of degrees $p,q$ and a nonzero section of $P\boxtimes Q$ vanishing on $Z$. More generally if $Z$ is invariant under a cyclic translation subgroup $H$ of order $g$ invertible in the field, with $g\mid p,q$ and $pq=r-g$, the same assertion holds. We also need one rank-two version. If $n$ is odd and divisible by three and $H$ has order three, we can take $P,Q$ stable of rank 2 and degree $n$.

Here is a common proof. Start with any bundles of the specified invariants, writing $U=P\boxtimes Q$. Let $g=1$ and $H$ trivial in the first case. In the other cases all translates of $U$ by $H$ are isomorphic to $U$. For the rank-two case this uses the determinant classification on $E$ and $3\mid n$. Since $U$ is simple and $H$ cyclic, choose an isomorphism for a generator and scale it so its $g$-fold iterate is the identity. Descend $U$ to $\bar U$ on the abelian surface $X=E^2/H$. The set $\bar Z=Z/H$ consists of $r/g$ points. We have
$$
       \chi(\bar U)=\operatorname{rk}(\bar U)\cdot(r/g)-1,
       \qquad \chi(\bar U,\bar U)=0 .
$$
These equalities follow by étale pullback and Riemann–Roch, using $n^2=4r-3$ in the rank-two case. All degree-zero twists of $\bar U$ have no higher cohomology. Indeed their pullbacks are exterior products of positive-slope stable bundles, and trace splits pullback since $g$ is invertible.

If every twist had injective evaluation at $\bar Z$, the Fourier–Mukai transform with the Poincaré kernel of $\bar U\otimes I_{\bar Z}$ would be a line bundle shifted by $-1$, by base change and the first displayed equality. Its self-Euler characteristic would be zero. But the [Poincaré equivalence](https://www.math.ias.edu/~bhatt/teaching/mat731f17/lectures.pdf#page=44) preserves that pairing and
$$
 \chi(\bar U\otimes I_{\bar Z},\bar U\otimes I_{\bar Z})
             =-2\operatorname{rk}(\bar U)^2\,|\bar Z|<0.
$$
The cross terms with the point sheaves give the right side and the point-point pairing is zero. Thus some twist has a nonzero section vanishing at the points. Pull it back, absorbing the degree-zero twist into the two factors. This proves the assertions.

## Assembling the sections

Take $t$ successive blocks, the two outer ones of length $j$ and the $t-2$ inner ones of length $j+1$. Their total length is $t(j+1)-2=B_t-1$. At a join with section of $P\boxtimes Q$ replace the terminal bundle of the left block by $L\otimes P^\vee$ and the initial bundle of the right block by $L\otimes Q^\vee$. The reductions in (1) are thus the slopes of $P,Q$, since the twisted duals have positive slope and no first cohomology. When both are lines we record a join by its ordered degrees. Use the following lists in order.

* $t=2$. Take $(m,m)$. Here $m^2=r-1$.
* $t=3$. Take $(a,b),(b,a)$ with $a=m+1/2$, $b=m-1/2$. We have $ab=r-1$.
* $t=4$, for $m$ odd and the cyclic configuration. Take $(a,b),(m,m),(b,a)$ with $a=m+1$, $b=m-1$. Both $a,b$ are divisible by two and $ab=r-2$, so use the order-two subgroup for the outer joins.
* $t=6$, for odd $n$ divisible by three and the cyclic configuration. Take $(a,b),(c,d)$, the rank-two join of slopes $(m,m)$, then $(d,c),(b,a)$, with
$$
          a=m+3/2,\quad b=m-3/2,\quad c=m+1/2,\quad d=m-1/2 .
$$
Here $ab=r-3$ with both factors divisible by three, and $cd=r-1$. Use the order-three subgroup at the two outer joins and the middle join.

By (2) each outer block has positive lower bound $c_j-a c_{j-1}$. For any inner block with end reductions $s,w$, (1) divided by $c_{j-1}$ gives
$$
                (n-s-w)\rho+sw-r .
$$
For $t=3$ the reductions are $(b,b)$, giving $\rho-a$. For $t=4$ they are $(b,m)$ or its reverse, again giving $\rho-a$. For $t=6$ they are $(b,c)$ or $(d,m)$ or their reverses, giving $\rho-a$ and $(\rho-a)/2$ respectively. Thus all the block sections can be chosen nonzero. At line joins multiply by the joining sections. A product of nonzero sections of line bundles on the integral variety $E^{B_t-1}$ is nonzero and the adjacent vanishing is automatic.

It remains to ensure a nonzero contraction at the rank-two join when $t=6$. For each bordering block consider the span in the generic endpoint fiber of the values of all its admissible sections as its other variables vary, ignoring the one-dimensional line factors. This is either the full dual fiber or a line. In the line case it defines after saturation a line subbundle $D$ of $P^\vee$ or $Q^\vee$ on $E$. Indeed one can expand in a basis of the sections on the other sites and take the span of the coefficient sections over the function field of $E$. Stability gives $\deg D\le -(n+1)/2$. Every block section then factors through $L\otimes D$ at that site, since the quotient is locally free and the projection vanishes generically.

If both spans are full, the nonzero joining tensor pairs nontrivially with a choice of values from the two blocks, since their other variables vary independently. If a span is a line, replace that factor of the joining bundle by $D^\vee$ and use the just-described factored block sections. For one replacement the dimension of sections at this join is at least $n(n+1)/2>2r$, and for two it is at least $(n+1)^2/4>r$. Thus a nonzero joining section vanishing on $Z$ exists by counting dimensions alone, with the actual chosen bundles. Now both spans are full in their respective fibers, so the contraction can again be chosen nonzero. Multiplication by the remaining nonzero line sections cannot kill the result.

We have constructed a nonzero section in $A_{B_t-1}^*$, proving the theorem. In particular the congruence losses in the cyclic construction cannot all be eliminated by better estimates on its slope sequence.
