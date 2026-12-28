# A nodal comparison with general pairs

This gives a finite certificate for the small test in [comparison.md](comparison.md). It generalizes the explicit cyclic setup of [fourteen.md](fourteen.md) to configurations where the associated degree-$m$ line parameters need not be rational over the coefficient field. The test operates on an algebra of dimension $r$ rather than constructing a splitting field.

Throughout $n=2m$, $r=m^2+1$, $a=mc+1$, $A=m-c$, $d=na-rc$, and $B=a-mA$. Take $0<A$, $0<B$ and $B^2\ge rA^2$. Use the same nodal cubic, cyclically glued bundles $E_k(h)$, and polynomial bases as in [fourteen.md](fourteen.md). Both charts now use the same coordinate. Let $(x_i,y_i)$ be $r$ pairs of distinct nonzero affine coordinates, all $2r$ different. Use $C=E_c(5)$, $D'=E_c(7)$ and $L=(n,2)$ in the implementations. Write $F,G$ for the one-step modifications. Stability of the two comparison bundles was proved in [fourteen.md](fourteen.md), and their evaluations are surjective on the nonzero chart by the free internal polynomial coefficients. The computations here take place in characteristic 10007.

## Algebra of gluing pairs

Write $\mathcal B$ for an algebra specified by two commuting matrices $U,V$ of size $r$ and a cyclic vector $e$ for $U$. In this section uppercase $U,V$ are matrices, and we call the rank-$m$ bundles $\mathcal U,\mathcal V$. Via $g\mapsto g(U)e$ the algebra is $k[t]/h$ for the monic relation $h$ of degree $r$ obtained from $U^re$. The centralizer of a matrix with cyclic vector consists of polynomials in it, by comparing values at that vector. Thus $U,V$ act by multiplication by two elements $u,v$. The code tests both are units and $h'(U)e$ is cyclic. The latter is equivalent to $\gcd(h,h')=1$. After scalar extension there are exactly $r$ geometric pairs $(u_\ell,v_\ell)$, with $u_\ell$ all distinct. Coordinates in the supplied basis and values on these pairs differ by an invertible matrix.

Here is the nodal coefficient construction for the matrices. Let $Z$ be the ordinary evaluation on all monomials of bidegree at most $(m,m)$ at the prescribed $r$ points. Project off the independent $(m-1)^2$ interior columns (both exponents between 1 and $m-1$). For lines $P=(m,u)$ and $Q=(m,v)$ the remaining columns of $p_u^m(x_i)\otimes p_v^m(y_i)$ after projection give a matrix $C(u,v)$ of size $2m$ by $2m-1$, ordered as $j0,0k,00$. They are respectively linear in $v$, linear in $u$, and bilinear. Its signed maximal minors have bidegree at most $(m,m)$. They can be recovered by ordinary grid interpolation using $m+1$ values in each coordinate, with each vector of minors obtained by a linear solve and a determinant. The function **graded** reduces monomials modulo those polynomials and their multiples by $u,v,uv$, using the free monomials for a basis to propose $U,V,e$. Correctness only uses the cyclicity, commutation and unit checks and the direct tests below. There is no assumption that an unverified elimination ideal has the right degree.

In each pair of lines we need the single section $s_\ell$ vanishing at all $r$ points. The last $2m-2$ rows of $C$ yield the vector of their signed maximal minors, with last component equal to the determinant of the block omitting the last column. These polynomials again have bidegree at most $(m,m)$ and are interpolated on the same grid, then evaluated in $\mathcal B$. The last component is checked to be a unit by cyclicity, so the projected system has kernel of dimension at most one at every geometric pair. The code fills the last row and column of polynomial coefficients by the two gluing rules and recovers the interior by a square subsystem of ordinary evaluation. It checks $Zs=0$ on the full coefficient array in $\mathcal B$. This proves existence and uniqueness up to scalar everywhere on the finite algebra.

Two further checks prove that all these sections together generate the point ideal locally on the product of the two curves.

* The evaluation $Z$ has rank $r$.
* The span of the polynomial coefficient rows of $s$, multiplied by $1,x,y,xy$, has dimension $(m+2)^2-r$.

Indeed the second span is then the whole space of bidegree $(m+1,m+1)$ sections on the product of normalizations vanishing on the $r$ points. Here one uses homogeneous coordinates to interpret the four multipliers as a basis of $(1,1)$. To see it cuts out precisely those points, let $f_i$ of degree $(m,m)$ separate the points, by the first check. For any other point $q$ there is either a vanishing section of degree $(m,m)$ nonzero at $q$ or some $f_i(q)\ne0$, since the complete system has no base point. In the latter case multiply $f_i$ by a $(1,1)$ section separating $q$ from point $i$. At point $i$, products by $f_i$ of $(1,1)$ sections vanishing there generate the maximal ideal, since $(1,1)$ gives an embedding. This proves the claim, including at infinity. At the two nodes rank is checked on fibers by pullback to the normalization. The $r$ points themselves lie in the smooth charts.

## The interval resolution

Choose $\eta,\theta$ satisfying
$$
                         \eta^m=\det U,\qquad \theta^m=\det V
$$
and put $\mathcal U=E_m(\eta),\ \mathcal V=E_m(\theta)$. Use lines $P_\ell,Q_\ell$ of the gluing parameters above. Over the splitting field the $r$ rows of the map
$$
   \mathcal U^\vee\boxtimes\mathcal V^\vee
                 \longrightarrow\bigoplus_\ell P_\ell^\vee\boxtimes Q_\ell^\vee
                                                                    \tag{1}
$$
are given by products of the two columns
$$
       (1+\eta u^{-m}x,u^{-1},\ldots,u^{1-m})^t,\qquad
       (1+\theta v^{-m}y,v^{-1},\ldots,v^{1-m})^t .
$$
These define line-to-bundle maps by gluing. The determinant twist cancels because $(\det C_\eta)^m=\eta^m$, and similarly on the other side. Hence every signed maximal minor defines a section of the corresponding $P_\ell\boxtimes Q_\ell$.

The function **kappa** writes the same columns in the basis of $\mathcal B$. At $(0,0)$ it checks that the left nullspace is a line whose generator is cyclic under $U^t$. In a geometric eigenbasis this means every entry of that generator is nonzero, so every maximal minor is nonzero there. At the prescribed pairs the function computes a right nullvector for each matrix. Thus all the maximal minors vanish on these pairs. By the uniqueness already checked they are nonzero scalar multiples of the $s_\ell$. In particular the ideal of maximal minors is exactly the point ideal. To verify the resolution locally, off the points a maximal minor is a unit. At a point the rank drops by one as checked by the nullity, and elimination leaves a two-entry column generating the maximal ideal at a smooth surface point. Its cokernel is that ideal by the regular sequence relation. This proves that (1) resolves the point ideal, with cofactor map given up to the indicated scalings by $s_\ell$.

Reshape each right nullvector as an $m$ by $m$ matrix. The code scales these by a weight vector, solved from a subset of entries, and checks the entire identity
$$
            \sum_i \operatorname{ev}_{\mathcal U,x_i}^t K_i
                            \operatorname{ev}_{\mathcal V,y_i}=0.      \tag{2}
$$
The only use of the weights is through this identity. It gives tests on the cokernel after composing with maps $\alpha:F\to\mathcal U$, $\beta:G\to\mathcal V$, exactly as in [fourteen.md](fourteen.md).

## The small kernel and cokernel tests

For the coefficient construction, solve the residue equations of [fourteen.md](fourteen.md) for these two Hom spaces, using $\eta,\theta$ in place of $\epsilon$. The rank calculation has two stages. With $Z_i=\operatorname{ev}_{C,x_i}$, the $j$-th row of the residues $D_i Z_i$ must have vanishing moments of orders $0,\ldots,t_j-2$ where $t_j=m-[j=0]$. Solve this homogeneous system by an invertible leading block. On the resulting nullspace impose the cyclic gluing equations with the minus sign at moment $-1$, again using an invertible block. Both Hom spaces are checked to have dimension $B$. Only the first $b=\lceil\sqrt{rA^2}\rceil$ basis vectors of each are used in (2). The code checks their original equations again.

For $H^0(F P_\ell^\vee)$ solve (3) of [fourteen.md](fourteen.md) simultaneously in $\mathcal B$. The unknown is an $a$-vector polynomial of degree $m$ with top coefficient $L_0 u^{-1}$ times its constant coefficient, where $L_0=2$ is the gluing of $L$. The $a(m-1)$ interior columns are constant, so eliminate them by a checked square subsystem. There remain $a-A$ equations on the constant vector in an affine pencil in $u^{-1}$. At $a-A+1$ field values of this variable solve by the first $a-A$ columns and multiply the resulting kernel basis by their determinant. These are the adjugate polynomials of degree at most $a-A$. Interpolate and evaluate in $\mathcal B$. One of the last free diagonal entries is the determinant itself, checked a unit by cyclicity for $U^{-1}$. Hence the nullity is exactly $A$ at every geometric pair. Back substitution gives the $A$ columns $f_\ell$ of polynomial sections, checked against the original equations. Reverse the calculation with $v$ for $g_\ell$.

As in [fourteen.md](fourteen.md), Riemann–Roch gives $H^1(FP_\ell^\vee)=0$ and $H^0(F\mathcal U^\vee)=0$, with the analogous two vanishings on the other side. Here products of bundles denote tensor products. We also have $H^1(F)=H^1(G)=0$ by the positive line twists. The resolution (1) now identifies the full kernel of the small ordinary join with the $rA^2$ columns $s_\ell(f_\ell\boxtimes g_\ell)$, allowing independent column choices of $f_\ell,g_\ell$.

## Contraction and rank in the algebra

Let $T$ be the common perturbation matrix. The ordinary composition $\alpha f_\ell$ is a scalar times the displayed column $P_\ell\to\mathcal U$. Indeed this Hom space has dimension one by stability, duality and Euler characteristic one. The code reads the scalar from its last component at point 1, multiplying by $u^{m-1}$. Write $N^F_\ell$ for these scalars arranged in a $b$ by $A$ matrix. For $M^F_\ell$ take the following contraction, with $v_\ell(y)$ the displayed second column in (1),
$$
   \sum_i (K_i v_\ell(y_i))^t \alpha(x_i)
      \big[(p_{L_0}^n(x_i)T)\, (s_\ell(-,y_i) f_\ell(-))\big].
$$
The bracket means applying a functional in section coordinates to a vector of sections, coordinate by coordinate. Specifically, if $f_\ell=\sum_j f_j x^j$, the coefficient multiplying $f_j$ is the dot product of the polynomial coefficients of $s_\ell(-,y_i)$ with entries $j$ to $j+m$ of the evaluation row times $T$, extended by a final zero. The last polynomial coefficient is determined by gluing, which accounts for this zero. Exchange sides, transposing $K_i$, for $N^G_\ell,M^G_\ell$. The tests on the derivative are then precisely
$$
          M^F_\ell\otimes N^G_\ell - N^F_\ell\otimes M^G_\ell .       \tag{3}
$$
In particular the use of the same $T$ on the two sides and the relative sign are mandatory for (2) of [comparison.md](comparison.md).

For products in $\mathcal B$ the code **chart** uses the basis $1,u,\ldots,u^{r-1}$ first, then evaluates the representative polynomials at $3r-2$ distinct base-field points. The contraction for $M$ contains at most three factors in the algebra, from the opposite column, the section $s$ and the section $f$. Thus interpolation at these points is exact before reduction modulo $h$. Reduction is by the columns $U^j e$. The final product (3) uses two already reduced factors and the same procedure. Expressing every entry of (3) in the supplied basis of $\mathcal B$ instead of its values at the $r$ pairs changes the columns by an invertible matrix for each pair of section indices. Hence the tested $b^2$ by $rA^2$ matrix has exactly the required rank after extension.

