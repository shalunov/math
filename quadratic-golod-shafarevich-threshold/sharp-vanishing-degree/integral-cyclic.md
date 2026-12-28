# Cyclic marks and labels in arbitrary characteristic

Here $p,q\ge 3$ and $r=pq+1$. This note removes separability restrictions in the cyclic resolution and in passing from the formal rank test to a nodal example. In particular we permit characteristics dividing $pqr$. The subsequent rank arguments require their own checks. We use the normalization coordinates $X,Y$ on the two nodal cubics of [fourteen.md](fourteen.md), and $e_j=(-1)^j$.

## Statement

Take the following finite schemes of marks and of line labels, respectively, on the two-dimensional tori:
$$
 Z_0:\quad X^r=1,\quad Y=X^p,\qquad
 S_0:\quad u^r=c_p,\quad v=(-u)^q,\qquad c_p=(-1)^{p(q+1)} .
$$
The corresponding opposite formulas are $X=Y^{-q}$ and $u=(-v)^{-p}$. Both projections are closed immersions in each case. Use the entire scheme in taking coordinates, even when its support has fewer than $r$ points.

**Lemma.** Every formal perturbation $Z$ of $Z_0$ as a length-$r$ subscheme gives a canonical formal perturbation $S$ of $S_0$. For general such $Z$ over any algebraically closed field, both $Z,S$ are reduced with separately distinct projections. The labels parametrize degree-$p,q$ line pairs $P_u,Q_v$ with a section vanishing on $Z$, its coefficient at $(0,0)$ normalized to one. For general $Z$ the exact sequence on the product is
$$
 0\longrightarrow U^\vee\boxtimes V^\vee
    \xrightarrow{\phi}\bigoplus_{(u,v)\in S}P_u^\vee\boxtimes Q_v^\vee
    \longrightarrow I_Z\longrightarrow0 .                         \tag{1}
$$
Use the cyclic bundles $U,V$ of ranks $q,p$ with lower degrees $p,q$ respectively, one summand one degree higher, and gluings $C_\eta,C_\xi$ of [fourteen.md](fourteen.md), where
$$
       \eta=\frac{(-1)^{r-q+1}}{\operatorname{Nm}X},\qquad
       \xi=\frac{(-1)^{r-p+1}}{\operatorname{Nm}Y}.               \tag{2}
$$
The norms are determinants of multiplication on the algebra of marks. At the cyclic point $(\eta,\xi)=(e_q,e_p)$. The rows of $\phi$ are dual to products of
$$
       a_u(X)=(1+\eta u^{-q}X,u^{-1},\ldots,u^{1-q})^t,\quad
       b_v(Y)=(1+\xi v^{-p}Y,v^{-1},\ldots,v^{1-p})^t.
$$
The construction of the line sections, the columns and the ordinary cokernel functional below is regular in coefficient coordinates through the cyclic fiber.

## The formal calculation

Let the algebra of marks be $B$ with basis $1,X,\ldots,X^{r-1}$, monic equation $g(X)=0$ and $Y=y(X)$ of degree below $r$. The $2r$ varying coefficients relative to $Z_0$ are denoted by $z$. This is a full chart since the indicated basis persists by openness. Start over $\mathbb Z[[z]]$. Likewise seek the labels in an algebra $A$ with monic equation $h(u)=0$ and $v=v(u)$, reducing to the displayed cyclic formulas.

Evaluate the $pq$ products of the line bases of [fourteen.md](fourteen.md) in $B$. At $Z_0$ the interior columns are $X^{j+pk}$ for $1\le j<p,\ 1\le k<q$. The columns $j0,0k$ give $X^j+vX^{j-1}$ and $X^{pk}+uX^{p(k+1)}$. They eliminate all but $1,X^{pq}$ by a determinant $\pm1$, independently of the parameters. The last column $00$ reduces to
$$
                        1-u(-v)^p,\qquad v-(-u)^q.                 \tag{3}
$$
Thus over the formal base there is a unique solution for the coefficients of the section with entry $00$ equal to one once the two residual equations vanish. Require these equations to hold modulo $h$. On the special fiber the second determines the $r$ coefficients of $v$ with derivative the identity. With these fixed the first is the remainder of $1-c_p u^r$, with derivative $c_p$ times the identity in the $r$ lower coefficients of $h$. This is an integral implicit system. Solving one order at a time gives $A$ and the section, with no division by an integer other than a unit. At the cyclic fiber its nonzero entries are
$$
              s_{00}=1,\quad s_{j0}=(-1/v)^j,\quad s_{0k}=(-u)^k.
$$

View the products $a_u,b_v$ as the $pq$ columns of a map into $A$ in affine frames. At the cyclic fiber take $t=u^{-1}$, $t^r=c_p$, and remove the nonzero constant factors in the second interior entries. The two lists are
$$
 (1+\alpha t^q,t,\ldots,t^{q-1}),\quad
 (1+\beta t^{pq},t^q,\ldots,t^{q(p-1)}),\qquad
              \alpha=e_q X,\quad\beta=c_p Y .
$$
The elimination just used, with $p,q$ exchanged and wrap factor $c_p$, leaves
$$
      1-\alpha(-\beta c_p)^q=1-XY^q,\qquad
                  \beta-(-\alpha)^p=c_p(Y-X^p).                   \tag{4}
$$
These generate the ideal of $Z_0$ scheme-theoretically. They form a regular sequence on the smooth chart. There is no rank drop on either node, by the zero charts and gluing. At $(0,0)$ the columns are the powers of $t$ through $r-2$ up to signs, so their annihilator gives a perfect multiplication pairing on $A$ via the coefficient of $t^{r-1}$. Indeed in the power basis the pairing has anti-diagonal ones and zeros below total exponent $r-1$.

## Identifying the two gluings without extracting roots

We need two identities over the formal base. The maximal minors of the column matrix vanish in $B$, and
$$
       (\det C_\eta)^p=\operatorname{Nm}u,\qquad
       (\det C_\xi)^q=\operatorname{Nm}v .                         \tag{5}
$$
It suffices to prove them over $\overline{\mathbb Q}[[z]]$, by the integral construction and injectivity of coefficient extension. Here is the argument there.

Over characteristic zero vary the $r$ distinct labels freely near $S_0$, with both coordinates independent. Choose the roots in (5) near $e_q,e_p$. They exist uniquely since $p,q$ are invertible and the initial norms are $e_p,e_q$. By (4) the simple drops lift uniquely, with no further drops by properness, and give $r$ marks. The determinant twists cancel by (5), so the matrix gives (1) with these marks by the local two-entry elimination of [nodal-resolution.md](nodal-resolution.md). At $(0,0)$ all row deletions are invertible on the cyclic fiber by the Vandermonde determinant. Consequently the cofactors give nonzero sections at each label and evaluate to zero on the marks. The implicit equations recover the original labels. Thus the map from varying labels to marks has a left inverse on formal parameter spaces of equal dimension $2r$. Its differential is invertible, so it is an isomorphism there.

To identify the roots as functions of the marks, write $\nu$ for normalization and tensor (1) on the second factor by $N_q=\nu_*\mathcal O_{\mathbb P^1}(q-1)$. This is exact since the resolution is locally split away from the smooth marked pairs and $N_q$ is locally free there. The lines $Q_v^\vee N_q$ are acyclic. The sheaf $V^\vee N_q$ has zero sections and one-dimensional first cohomology by the normalization splitting. Pushing forward gives $U^\vee$ as the kernel of
$$
       H^0(N_q)\otimes\mathcal O \longrightarrow
                         \bigoplus_{(X_i,Y_i)\in Z} k_{X_i}
$$
with rows $1,Y_i,\ldots,Y_i^{q-1}$ up to scalings. In particular $\det U$ has divisor class $\sum X_i$, so its gluing is $(-1)^r/\prod X_i$, by the polynomial with these zeros. This is $(-1)^{q-1}\eta$. The other gluing follows by reversing the calculation. This proves (2) for the chosen roots in characteristic zero, and hence both required integral identities.

## Generic separability over a field of any characteristic

Base change the formal calculation to a field $k$ and consider the map from the completed chart of marks to the completed chart of labels. Its closed fiber is zero-dimensional. Indeed when the labels are fixed at $S_0$, (5) fixes the two gluings at their cyclic values modulo nilpotents, even for inseparable powers. On the reduced fiber, vanishing of all minors in $B$ and (4) force the subscheme of marks to lie in $Z_0$. Both have rank $r$, and the resulting surjection of free algebras of this rank is an isomorphism. All mark coordinates are therefore fixed on the reduced fiber.

The resulting homomorphism of complete power series rings in $2r$ variables is finite. To see this, lift a basis modulo the ideal of the label parameters and express coefficients recursively in powers of that ideal. It is primary to the maximal ideal by the closed-fiber calculation, so the series converge. The map is injective by equality of dimensions, since a nonzero ideal in the source would lower dimension. In particular the discriminant of a general monic $h$ stays nonzero generically. Both label coordinates remain generators by the two cyclic formulas, and similarly for the marks.

For completeness the column map in families is to the direct image of $P_u^\vee\boxtimes Q_v^\vee$ over the finite flat label algebra, a rank-$r$ bundle, so (5) cancels its determinant twist also before splitting. Its ideal of maximal minors agrees with the ideal of the marks near the cyclic fiber. Indeed containment follows from the integral identities. Equality follows by (4) and Nakayama, since the quotient by the latter ideal is flat over the base and hence the ideal specializes exactly. Properness removes any extra support. An $(r-2)$-minor remains a unit locally on the drops. The last two entries after elimination are a regular sequence, and the cokernel is the ideal by its Koszul presentation. This gives (1) upon passing to the reduced generic labels. All its cofactors there have nonzero coefficient at $(0,0)$, since the perfect multiplication pairing on the annihilator there persists by a unit determinant, and on a product of fields this means each weight is nonzero. Thus we may use the normalized sections above.

## The ordinary functional and how to use the test

In $B$ write $\tau$ for the coefficient of $1$ in the $X$-basis. At $Z_0$ this selects multiples of $r$ in exponents, and its multiplication pairing is perfect by the complementary powers. It remains perfect in the formal family. The dual of paired evaluation of $U,V$ has a one-dimensional kernel, including at the cyclic point. In fact tensor the resolution with $U\boxtimes V$. Higher cohomology in the middle term vanishes by stability and the slope inequalities for each line. This holds also for the direct image over a nonreduced algebra, by filtering the algebra by simple quotients. The top cohomology of $\operatorname{End}U\boxtimes\operatorname{End}V$ has dimension one, by stability as in [fourteen.md](fourteen.md), duality and Künneth. The cokernel of paired evaluation identifies with this group, since $H^1(U)=H^1(V)=0$. This proves the assertion. A nonzero functional thus lifts by ordinary elimination with a unit minor.

Write the functional as pairing with a matrix $\kappa$ over $B$ followed by $\tau$. At $Z_0$ it is given up to a common scalar by
$$
 \kappa_{00}=X^{-p},\qquad
 \kappa_{j0}=X^{-p}(-X^{-p})^j,\qquad
 \kappa_{0k}=X^{-p}(-X)^k,\qquad \kappa_{jk}=0\quad (j,k>0).       \tag{6}
$$
For verification over characteristic zero, the local Koszul pairing in [cyclic-comparison.md](cyclic-comparison.md) puts each block in the fiber kernel of the column map. Its generator with $00$ entry one follows by the recurrences in (4), undoing the scalings of the second list. Testing sections supported in component zero with free powers $X^a,Y^b$, $1\le a\le p,1\le b\le q$, forces the weight on this generator to be proportional to $X^{-p}$, since $a+pb$ runs over exactly the residues other than $p$. Over characteristic zero $\tau$ is the average. The entire resulting annihilation identity with $\tau$ is integral in the power basis, so it holds in all characteristics. Formula (6) remains nonzero since $\tau$ is perfect. No ordinary trace is required in positive characteristic.

Consequently one may test the two terms of the derivative in [nodal-resolution.md](nodal-resolution.md) in coefficient coordinates as follows.

* Work over disjoint projections, using a scale $\rho$ on the second physical chart if necessary. Use the imposed values modulo the monic marked polynomial in all modifications. The evaluation of the input at the marks is a quotient onto a free module over $B$ by the individual surjections. Along an output projection the marked subscheme is Cartier, so this prescription still gives a locally free modified bundle, by splitting the quotient locally.
* Solve for the line-twisted sections over $A$. A basis at all cyclic labels with $H^1=0$ lifts by a split maximal minor locally on the finite algebra, or by lifting a basis modulo its radical. Use the normalized section above and pair the output of the two derivative terms against the lifted functional using $\tau$. Record every entry of the resulting row as its $r$ coefficients in $A$. At reduced general labels this is precisely an invertible change of the column coordinates. The ordinary section factors multiply as functions in $A$.
* An auxiliary full-rank minor of these rows, obtained even after taking successive limits of subspaces, implies full rank for general marks provided the rows lift on a deformation on which the Hom dimensions are the expected ones. Indeed the formal constructions are regular wherever the relevant minors are units. One may perturb a point with these ranks to the generic formal chart, where (1) splits over the labels after scalar extension. There the usual kernel and cokernel calculation applies. This argument needs no splitting of the labels on a constrained graph, and does not identify a trace with an invertible coordinate change there.

As usual the input evaluation matrices at cyclic gluing zero are limits of those of bundles with nonzero gluing. Once the ordinary dimensions and derivative test hold, the same minors persist on returning to honest inputs and then smoothing by [comparison.md](comparison.md). This lemma concerns geometric existence. Obtaining a rational specialization over a finite field is a separate question.
