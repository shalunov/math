# Separating the high sections in the multi-column comparison

Work in characteristic zero with the notation and hypotheses of [graph-rows.md](graph-rows.md), in particular $m\ge3A+3$, $A\ge2$. The comparison in [comparison.md](comparison.md) has $r A^2$ kernel columns and $B^2$ tests on general smooth data. We reduce injectivity to a test with just $r$ columns, one for each label, at the cyclic marks.

Use physical coordinates $(X,\rho Y)$ in (8) of the row calculation. For a section polynomial $a$ take the single physical endomorphism
$$
 T a = \lambda\,g_0\,a(0) + g\,\sum_{h=1}^{A-1}a(z_h),
 \qquad g(y)=y^{m-1}+y^m,\qquad g_0(y)=y.                          \tag{1}
$$
Take distinct general nonzero $z_h$. All these outputs are interior sections. Use lifts of the $B$ ordinary rows on the two sides. On the general fiber the interval resolution applied to the one-step bundles $F,G$ has kernel the direct sum over labels of
$$
              s_i \big(H_i\boxtimes H'_i\big),\qquad
 H_i=\operatorname{Hom}(P_i,F),\quad H'_i=\operatorname{Hom}(Q_i,G).
$$
Here $P_i,Q_i$ are the two line factors of the resolution. This follows by the vanishing of $H^1$ after the line twists in the row calculation and the vanishing of $\operatorname{Hom}(U,F),\operatorname{Hom}(V,G)$ on the general fiber by the transverse calculation. The dual cokernel tests are $\alpha,\beta$ followed by the ordinary functional $\kappa$. Equivalently, the tested derivative for $f\in H_i$ and $f'\in H'_i$ is
$$
                  M_i(f)\otimes N'_i(f') - N_i(f)\otimes M'_i(f').     \tag{2}
$$
As in [collision-separation.md](collision-separation.md), $N_i$ reads the scalar of $\alpha f$ in the cyclic generator, and similarly for $N'_i$. For a term $a\mapsto g\,a(z)$ in (1), $M_i$ on row $\alpha$ is
$$
       \sum_s g(X_s)s_i(z,Y_s)
          \big(\alpha(X_s)f(z)\big)^t\kappa_s b_{v_i}(Y_s).
$$
For $M'_i$ use $g(\rho Y_s)s_i(X_s,z/\rho)$ with $\beta(\rho Y_s)f'(z/\rho)$ and $\kappa_s^t a_{u_i}(X_s)$. These formulas use the charts on the two curves indicated in the row calculation. The Hom spaces from the line factors have constant dimension $A$ locally, so the columns lift. The tested matrix specializes wherever the lists are disjoint, including at $\tau=0$ with the prescribed lifted tests. We use no assertion of constant ordinary kernel dimension on a graph.

## The reduced test

At $\tau=0$ the right side is on the exact graph. Choose high sections in $H'_i$ with scalar polynomials of degrees $1$ through $A-1$ interpolating the unit columns at $z_h/\rho$, so that the $h$-th evaluates to $R(z_h/\rho)$ there and zero at all other input points of (1). This is ordinary interpolation on nonzero distinct points. For these columns $N'_i$ vanishes. Thus on the whole right high part (2) is supported in the right output subspaces
$$
                      D'_h=\operatorname{im}\Lambda_{z_h/\rho}^\vee
$$
where the maps are (9) of the row calculation on the lifted right tests. The $D'_h$ are independent and $m$-dimensional. Project the right side of (2) modulo their sum, equivalently restrict to the common kernels of the $\Lambda$'s.

Now let $\delta=0$ also, keeping $\rho$ general to maintain disjointness. On the left we have the same high basis at $z_h$, and independent spaces $D_h=\operatorname{im}\Lambda_{z_h}^\vee$. The left high columns paired with a right primary section are supported separately there. On projecting the left side modulo their sum only the primary-primary columns remain.

Write $K=m-3A$. On each side let $C(T)$ be the product of the corresponding $E(T)$ of (6) in the row calculation and the additional factors from the high evaluation points, using $z_h$ on the left, $z_h/\rho$ on the right. Use the following rows on this double quotient, with $t=-u/l_0$ or the reversed parameter as appropriate:
$$
                     C(t^{-m})\,t^{-mj+d},
            \qquad 0\le j\le K,\qquad 0\le d<m .                    \tag{3}
$$

**Reduction.** It suffices to prove rank $r$ on the primary-primary columns using (3), retaining only the part of (1) with $g_0$. One can also use a collision limit of this last test as specified below.

We prove this by verifying the two discarded groups of columns. The test on the primary pair, if it succeeds, gives full column rank there for general $\lambda$ by the leading coefficient. The right high columns and the left high columns when tested on the cyclic data are independent of $\lambda$ since they vanish at zero on the high side and the ordinary high compositions are zero. All rank conditions are open, so it suffices to check each separately in the indicated subfamily. In particular an individual high evaluation rank can use a limit in one $z_h$ without coalescing other evaluation points.

## Fourier calculation for a single high point

Here put $\delta=\tau=0$ and use $\rho\to1$, multiplying the varied matrices by a common simple zero at $1$. The only leading contributions are residues, since $X_s$ and $\rho Y_t$ collide simply at $\rho=1$. The point weights in (3) of [cyclic-comparison.md](cyclic-comparison.md) are proportional to $s^{-m}$. Indeed the first components of the section spaces of $U,V$ contain the interior monomials of degrees $1,\ldots,m$. Their paired evaluations have powers $a+mb$ for $1\le a,b\le m$, giving all residues except $m$ modulo $r$. Fourier inversion forces precisely the indicated weights.

Take right or left rows on which $\Lambda_z$ selects the coordinate $d$, with $z=z_h$ now that $\rho\to1$. They can be chosen in (6), independently of $l$ and regularly in $z$ near zero, by dividing $E(T)$ by $E(-z)$ in each coefficient column. It is enough to select this single value since the high contribution is in the dual of that value map. Let $l\to\infty$ in the regularized varied functional. In (4) of the row calculation only the first target component survives. The evaluation of $R(z)$ contributes $(-z)^j(Y-z)$ at a pole with output coordinate $Y$. The conversion factors from $1-y^r$ to the common regularization are nonzero constants independent of the pole, on each side separately. The right pole at $Y$ uses the pair $s=Y^{-m}$ and the left pole the pair $s=Y$.

Consequently the right functionals, up to a nonzero common scalar, become
$$
\begin{aligned}
 R_d(u;z)&=\sum_{Y\in\mu_r}Y^{md}(1-z/Y)g(Y)
 \left[P(t)P(-t^m)(1+v z^m)
       +\sum_{k=1}^{m-1}(t^{m-k}-t^{-k-1})(z/Y)^k\right],
                    &t&=-1/(Yu).
\end{aligned}                                                       \tag{4}
$$
Here $P(t)=1+t+\cdots+t^m$ and $v=\varepsilon u^m$. The left functionals become
$$
\begin{aligned}
 L_d(v;z)&=\sum_{Y\in\mu_r}Y^{md+1-m}(1-z/Y)g(Y)
 \left[P(t)P(-t^m)(1+u z^m)
       +\sum_{k=1}^{m-1}(t^{m+k}-t^{k-1})(z/Y)^k\right],
                    &t&=-Y/v.
\end{aligned}                                                       \tag{5}
$$
For verification on the right, the first entry of $\kappa_s^t a_u$ after removing the point weight is $P(t)$, and $s_i(Y^{-m},z)$ equals $P(-t^m)(1+v z^m)+(1-1/t)\sum_{k=1}^{m-1}(z/(Yt))^k$. On the left the first entry of $\kappa_s b_v$ after removing the point weight is $P(t)$ with the new $t$, and $s_i(z,Y^m)=P(-t^m)(1+u z^m)+(1-1/t)\sum_{k=1}^{m-1}(zt/Y)^k$. Use $P(t)(1-1/t)=t^m-t^{-1}$ in both.

Since $t^r=-\varepsilon$,
$$
               P(t)P(-t^m)=
                 \sum_{a,b=1}^{m-1}(-1)^b t^{a+mb}.                 \tag{6}
$$
Indeed the two boundary columns at $a=0,m$ telescope except for their end terms and the two remaining rows at $b=0,m$ cancel those end terms. Set $z=0$ after first dividing the row $d=0$ by $z$. For $d>0$, on the right only exponent $md+m-1$ in (6) contributes. On the left only $r-md$ contributes. For $d=0$ the constant terms vanish and the linear coefficients arise only from $k=1$, with powers $t^{m-1}$ and $-1$ respectively. Thus, up to invertible row scalars, the resulting vectors for $0\le d<m$ are
$$
                   u^{1-m}u^{-md},\qquad v^{md}.                    \tag{7}
$$

## The two ranks

For a fixed right high point, the vectors of the varied functionals paired with $u_i^{-e}$ for $0\le e\le m$ have rank $r$ in the label index. Indeed (7) yields a common nonzero monomial times the powers $u^{-md-e}$, whose indices cover $0$ through $m^2$. This proves the open rank condition for the lifted right rows at general $\delta$, $\tau=0$, using the varying line parameters there. At general such $\delta$ the left input and output are on the opposite graph and its output list can be taken general for [opposite-graph.md](opposite-graph.md), with the proviso on the deformations given below. The lemma there provides $A$ separate copies of these moments (removing powers of $l$ by row scaling), after choosing a basis of $H_i$ separately for each label. Thus the $rA$ columns for that right high point are independent. Distinct high points use independent right output spaces.

For a fixed left high point at $\delta=\tau=0$, the projected ordinary primary right rows contain, after a common nonzero label factor and row scalings, all powers $v^{d-mj}$, $0\le j\le K$, $0\le d<m$. This is (3), since $v\in\mu_r$ has $v^m=\varepsilon/u$ and the argument in (3) on the right is the power $-m$ of $-v/(l\rho^{2m})$. Multiplying by (7) gives exponents
$$
                   m d_1+d-mj,\qquad 0\le d_1,d<m,\quad 0\le j\le K .
$$
They cover all residues since $K\ge1$. The common nonzero factor can be removed before taking the limits. This proves rank $r$ for each left high point. Again the output spaces are independent.

In (8) of the row calculation one may add arbitrary terms of order $\delta^2$ to the right side of the first equation and terms of order $\tau^2$ to the second. This does not affect any limiting rows. At $\tau=0$ the outputs of the left side are then general on the opposite graph at the generic point, since the $r$ independent higher coefficients vary $Y^{-m^2}-Y$ independently and each of its derivatives at the cyclic roots is $-r$. This justifies the use of the interpolation lemma.

The double projection first proves independence for the right-primary columns after the right projection at the cyclic limit, using the left high ranks and primary test. This is open along the right graph. The right high ranks then prove full rank there. Finally lifting in $\tau$ proves full rank at disjoint general data of the prescribed family.

## Collision limits for the reduced test

One can coincide the physical lists at the cyclic limit by taking $\rho=1$ and simultaneously letting $\delta\to0$ on the right graph. For clarity the preceding reduction was stated first at disjoint cyclic lists. In this simultaneous limit multiply the entire derivative by a common power of $\delta$ before specializing. At the highest pole order its entries use only the cyclic sections, limiting rows and special residues, exactly as in [collision-separation.md](collision-separation.md). The right projection is regular by the surjectivity in [graph-rows.md](graph-rows.md). For the left high rank and the primary test it suffices to use the same highest-order specialization with general collision weights. This last point requires that the two rank conditions hold on a common irreducible family of **leading** matrices. One must not only check the left high rank at uniform simple collisions and the primary rank at a more singular special fiber without connecting the two. The simple collision rate at $Y$ from (8) is
$$
            \frac{ b_L(Y)+mY^{1-m} b_L(Y^m)}{r},                    \tag{8}
$$
for $X_s-\rho Y_t$ with $s=Y$, $t=Y^{-m}$. Indeed $\dot Y=-b_L(Y)/r$ and $X=Y^{-m}$ on this graph. The family (5) of the row calculation includes a free multiple of $Y$. Sending its coefficient to infinity, up to a common scale, gives rates proportional to $Y$ just as for $\rho\to1$. Thus the simple-collision leading matrices have the left high ranks for general parameters by (4)–(7). The reduced primary test can be checked in any further limit of those leading matrices where denominators are cleared by common scalars. If it succeeds, both conditions hold simultaneously at general simple rates, by openness. The right high rank and opposite-graph lemma apply by the same reasoning for general simple rates (or by openness in $\rho$ after the right projection).
