# Two integral derivative certificates

**Theorem.** The least first zero with nine generators and 21 independent quadratic relations is **16 over every infinite field**, attained generically. Also the central comparison at eight generators of [eight.md](eight.md) is injective for general data in every characteristic. This second statement still requires the earlier comparison from that paper to give sharpness.

## Inputs

Use the [outer proof](outer-cases.md) at nine and the central step of [eight.md](eight.md) at eight. The raw spectra, admissibilities and slope inequalities there are independent of characteristic by [general-characteristics.md](general-characteristics.md) and [chain-monodromy.md](chain-monodromy.md). For nine use $j=5,h=7,k=2,\sigma=52/11$, with the path beginning at $903/191$. As in [outer-blocks.md](outer-blocks.md) the same comparison applies to the other outer block by reversal and changing the sign of $T$.

Here are the two local types, each given by $(P,Q,a,c,s)$, with ranks $c$ and degrees $a$. Write $p,q$ for $P,Q$ on the left.

| $n$ | Left | Right | Section ranks $A,A'$ | Hom dimensions $B,B'$ |
|---|---|---|---|---|
| 9 | $(5,4,38,7,1)$ | $(4,5,47,11,-1)$ | 5,4 | 18,27 |
| 8 | $(4,4,57,13,1)$ | $(4,4,57,13,-1)$ | 7,7 | 29,29 |

Use the [integral cyclic lemma](integral-cyclic.md) with the [uniform collision](integral-graphs.md), as in [seven-uniform.md](seven-uniform.md). Use the physical line of gluing 1, the cyclic input gluings of parameter 1, and the floor-increment splittings of [eight.md](eight.md). Set
$$
 r=pq+1,\qquad X^r=1,\quad Y=X^p,\quad
 u^r=c_p=(-1)^{p(q+1)},\quad v=(-u)^q .
$$
Work throughout in the full coefficient bases, including when the schemes are nonreduced. Locally take $(z,w,g)=(X,Y,u)$ or $(Y,X,v)$, respectively. Then $z=w^{-sQ}$ and $g^r=(-1)^{P(Q+1)}$.

Follow the sparse integer calculations in [integral_small.py](integral_small.py). For clarity, with $C(z)$ denoting the input section matrix, the two systems per side are as follows.

1. For the map from the modified bundle to the upper bundle use numerator $D(w)$ over $1-w^r$, a $Q$ by $a$ matrix with $j$th row of degree at most $d_j=r-Q+[j=0]$, starting at row zero. Its reduction is $R(w)C(w^{-sQ})$ for unknown $Q$ by $c$ matrix $R$ of degree less than $r$. Impose the zero coefficients above each $d_j$ and the top row coefficients $D_{j,d_j}=-(C_{(-1)^Q}D(0))_j$ with cyclic gluing matrix as in [fourteen.md](fourteen.md). These are the polar and gluing conditions of [seven-uniform.md](seven-uniform.md).
2. For the twisted sections solve $C(w^{-sQ})f(w)=0$ modulo $w^r-1$ with $f$ an $a$-vector polynomial of degree at most $Q$, top coefficient $g^{-1}f(0)$. Expand over $1,g,\ldots,g^{r-1}$.

Each system admits a unit pivot at every row after eliminating preceding pivots. Thus there is a full row minor of determinant $\pm1$. Back substitution sets the free variables to successive unit vectors in their original order and the code checks every original equation. The nullities are $B,rA$ on the left and $B',rA'$ on the right. In particular the second system is surjective over the entire label algebra and the kernels there are locally free. This justifies lifting on the formal chart. Interior powers of the input coordinates give the individual evaluation surjections, and the numerical types of the inputs are coprime so smoothing to general stable inputs is available by the final argument of [eight.md](eight.md).

## Derivative entries

Use $\kappa$ in (6) of [integral-cyclic.md](integral-cyclic.md), its two columns $a_u,b_v$ there (respectively of sizes $q,p$), and
$$
 S(X,Y)=\left(1+uX^p+\sum_{i=1}^{p-1}(-1/v)^iX^i\right)(1+vY^q)
                  +(1+uX^p)\sum_{j=1}^{q-1}(-u)^jY^j .
$$
The ordinary entry is $N=(D(0)f(0))_0$ in either local frame. The two varied entries before the label extraction are
$$
\begin{aligned}
 M_L&=[1]_X(\kappa b_v)^tD_L(X)\operatorname{ev}_XT\big(S(-,Y)f_L(-)\big),\\
 M_R&=[1]_X(\kappa^t a_u)^tD_R(Y)\operatorname{ev}_YT\big(S(X,-)f_R(-)\big).
\end{aligned}
$$
Use the literal common $T$ in the verifier in section basis $1+t^n,t,\ldots,t^{n-1}$. The functions **omega** and **matrices** expand these formulas. All Laurent powers of $u$ reduce with the signed wrap $c_p$, in particular in converting the $v$-coordinates of right sections.

Take all left section vectors and every $r$th right section vector starting with the first. On each such pair take the entries
$$
                   [1]_u(M_LN_R+N_LM_R)
$$
against all Hom pairs. The plus sign after collision and the validity of testing these combinations without proving independence separately are explained in [seven-uniform.md](seven-uniform.md). In particular each term before extracting the constant uses multiplication in the label algebra. The contraction uses 64-bit integers only after checking the individual factors have absolute value at most $10^6$, so the absolute sum is at most $2r\,10^{12}<2^{63}$. All other integral sums use unbounded integers.

In each case choose the pivot columns first modulo 2, then independently modulo 3, in the original order. Compute each corresponding determinant over the integers. The nine transcript records two order-420 determinants of gcd 1. The eight transcript gives gcd 1 at order 833. Reproduce with NumPy and python-flint, assertions enabled.

~~~
OPENBLAS_NUM_THREADS=1 python3 integral_small.py 9 8
~~~

The required test dimension is $rAA'$ by the interval resolution. Thus in every characteristic one of the minors is sufficient. The lifting, smoothing and openness arguments above give the two stated comparisons. For nine both modified outer blocks and the strict middle path now give the full rank in degree 16 with one homogeneous relation space. The lower bound and infinite-field genericity follow from [boundary.md](boundary.md). No rational specialization to each finite field is asserted.
