# Formal graph directions, residues and moment interpolation

This note gives the characteristic-free changes to [graph-rows.md](graph-rows.md), [unequal-graph.md](unequal-graph.md) and [opposite-graph.md](opposite-graph.md). Use [integral-cyclic.md](integral-cyclic.md) for the resolution, so the algebra of the marks at the cyclic point is $B=k[X]/(X^r-1)$ with $Y=X^p$, and that of the labels is $k[u]/(u^r-c_p)$. Use $p=q$ or $|p-q|=1$, $r=pq+1$. We work over an algebraically closed field and may extend it.

## Two independent directions

The torus functions
$$
                    b_L=X^p-Y,\qquad b_R=Y^{-q}-X
$$
generate the ideal of the cyclic marks. There are $2r$ formal coordinates on the marked chart given by the coefficients of $b_L$ in the power basis of $Y$, and those of $b_R$ in the power basis of $X$. In fact both powers are bases by openness. To check the linear part, consider a tangent vector on which both sets of coefficients have zero derivative. Modulo the square of the parameter the subscheme is then contained in the unchanged cyclic scheme, hence equal to it by flatness and equality of lengths. The linear part is thus bijective by dimension, proving the assertion by formal inversion. This uses no pointwise Jacobian.

Prescribe the first set of coefficients as a series in $\delta$ and the second in $\tau$, each with zero constant term. On $\tau=0$ one has the exact second graph $X=Y^{-q}$. Every perturbation on this graph can be used. Equivalently its parameters are the coefficients of the monic equation of $Y$, since $X$ is determined and all the $Y$ powers remain a basis. On this axis arbitrary changes in the first coefficients starting at any chosen order correspond bijectively to arbitrary changes of the monic polynomial starting at that order. In particular these higher coefficients can ensure general position on the opposite graph. The other axis works the same way with the variables interchanged in the reversed charts. The full-rank tests on a general opposite graph are open in the coefficients of a polynomial, so even after prescribing a finite jet one can achieve them by taking independent coefficients at the next order. Here a jet specifies finitely many terms of a formal series.

## Quotients and residues

The map $\pi:x\mapsto y=x^p$ of projective lines is finite flat in every characteristic. Over the exact graph, the computation of the quotient of the normalized one-step modification goes through using the ideal of the entire marked divisor on the source of $\pi$. Namely, in each component the modification of $\pi_*\mathcal O_x(p+pq)$ is $\pi_*\mathcal O_x(p+pq-r)$, by exactness of finite pushforward and the isomorphism of the marked divisor with its projection. This is $\mathcal O_y^p$ by the powers through $p-1$. The kernel line $\mathcal O(q-c)=\mathcal O(A)$ is unchanged. Thus (1) of [graph-rows.md](graph-rows.md) and the calculation of $\Lambda_z$ there hold through the cyclic point. This does not require a choice of distinct inverse branches of $\pi$.

The cyclic equations for the primary section, the high sections and the row polynomial $N$ in the two graph notes use only reduction modulo $x^r-1$, with powers as a basis. The resulting pole formula (4) of [graph-rows.md](graph-rows.md), with $m$ in the exponent replaced by $q$, is a formula for the numerator of a row after multiplication by $1-y^r$, reduced modulo that equation. It follows by the same telescoping polynomial identity. Meromorphic rows have at most that divisor of poles, by the local split description of the modification.

In pairing with a variation of the reverse Hom equations the residue of a numerator $D(y)$ is now the **sum of residues**
$$
           \sum_{y^r=1\ \mathrm{on\ the\ support}}
                \operatorname{res}_y\frac{D(y)\,dy}{y(1-y^r)}
                      =-[1]\big(D\bmod(y^r-1)\big),                \tag{1}
$$
where $[1]$ extracts the coefficient of $1$ in the power basis. Indeed a multiple of the marked equation does not matter locally. Take a representative of degree below $r$. The only contribution away from these poles comes from zero, with residue its constant coefficient, proving (1) by the global residue theorem. This is precisely the Serre pairing with the boundary map for the imposed divisor: locally one lifts a prescribed value modulo its equation, pairs with the meromorphic row and takes the residue against $dy/y$. Changing the lift adds a regular differential at that support point. This description works also for poles of order greater than one.

In the notation of (7) in the equal graph note, the test is consequently coefficient extraction on $C(-1)^{j'}Y^{j'+\ell+qd'}b(Y)$ with a common minus sign. At the cyclic point the change of the two projection coordinates permutes powers since $(pq,r)=1$. The cyclic transverse ranks proved there by testing the exponents and using distinct free $q_i$ therefore hold in every characteristic. A Vandermonde in those parameters is invertible by distinctness. The conditions $1-l_0^{-m}q_i^2\ne0$ are possible over the infinite base. For $p=q+1$ the first-order calculation with $b(Y)=Y^{-\lfloor q/2\rfloor}$ in [unequal-lift.md](unequal-lift.md) likewise holds. Its use of the derivative $-r$ to choose this displacement is replaced by the formal coordinates above.

For the first-order upper bound when $p=q-1$ the matrix recursion and Cayley–Hamilton argument of that note apply in every characteristic. In particular the common residue vector in the quotient calculation can be taken modulo the output divisor. Equivalently the bound along the graph can first be proved at reduced general marks with separately distinct projections. They are dense even for an inseparable power map, since arbitrary distinct inputs generically have distinct outputs. The same first-order minors vanish identically on the graph by regularity after splitting its constant-rank block. The second-order lower bound requires separate analysis.

## Arbitrary-characteristic interpolation

For $T$ moments on the opposite graph it suffices that
$$
                      (p+q+T+1)A\le r-2q-1 .                    \tag{2}
$$
This is the lemma of [opposite-graph.md](opposite-graph.md), using the unequal substitutions at the end of [unequal-graph.md](unequal-graph.md), with the following replacement for the high-multiplicity-root argument.

Put $b=q+T+1$. The zero-endpoint path calculation gives the same polynomial $C$ with $\deg C\le q(b-1)+A-1$ and
$$
 S=1-(-1)^p x^r+\sum_{i=q+1}^{r-q-1} f_i x^i .
$$
The $f_i$ are arbitrary, independently, since they are the middle coefficients up to signs. All possible exponents of $SC$ belong to the **fixed** set of nonnegative integers at most $q(p+b-1)+A$ with residue $0,\ldots,A-1$ modulo $q$. There are at most $(p+b)A$ such powers. Put $M=r-2q-1$. Choose $M$ distinct nonzero elements of the field so that the evaluation of those powers has full column rank. This is possible because they are distinct monomials as functions on an infinite field, and (2) gives the dimension inequality. Choose the $f_i$ so that $S$ vanishes at all $M$ points. Their coefficient matrix is a row scaling of an ordinary square Vandermonde by the consecutive free degrees, so this is possible. It follows that $SC=0$, hence $C=0$. This proves the required block independence. For $p=q=m$, $T=m+1$, $m\ge3A+3$, (2) holds since $(3m+2)A\le m^2-2m$.

The section count, controllability by the signed shift and extraction of $\Gamma P^d$, $0\le d<T$, in the original proof use only this independence and linear algebra. To use them at nonreduced labels, impose the simultaneous isomorphism for $\Gamma$ at the finitely many residue fields of the label algebra after extension to an algebraic closure. The same determinant is a unit over the algebra. Its coordinate isomorphism gives $A$ separate copies of $(l_0/u)^d$ on the section coordinates, since that identity follows from the endpoint equation over the algebra. Here $A$ denotes the number of sections, as in the graph notes.

## Uniform collision

Throughout the rank tests one can first keep the physical scaling $\rho$ general, take the two graph limits and then let $\rho\to1$ at the cyclic schemes. On the first side the pole denominator in the output coordinate is then $1-(X/\rho)^r=1-\rho^{-r}$. On the second side it is $1-(\rho Y)^r=1-\rho^r$. Multiply the entire varied test by $1-\rho^r$. The ratios are $-\rho^r$ and $1$, so even when this factor has a multiple zero both limiting constants are units. All regular terms vanish. The pole evaluations now use the numerator formula above and the power-basis functional (6) of [integral-cyclic.md](integral-cyclic.md). In every resulting Fourier calculation an average means extraction of the constant coefficient after power reduction. Its value on a monomial is one for exponents divisible by $r$ and zero otherwise. On labels all residues of powers of one generating coordinate are a basis, since its $r$-th power is a nonzero constant. This proves the uniform collision rules in every characteristic. It makes no assertion about arbitrary pointwise collision rates.
