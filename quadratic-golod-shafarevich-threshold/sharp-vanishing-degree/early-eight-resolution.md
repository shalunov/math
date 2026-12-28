# The opposite interval on the nodal cubic at eight

This note supplies the resolution and its deformation used in [early-eight.md](early-eight.md). It is an analogue of [integral-cyclic.md](integral-cyclic.md) for $r=6\cdot3-1=17$, where the **line pairs are on the left of the resolution**. The interval is $(17/3,6)$. All cyclic fibers below are schemes, including in characteristic 17.

## Marks, labels and the resolution

Take nodal genus-one cubics with coordinates $X,Y$ on the normalizations. Use the convention of [fourteen.md](fourteen.md), so the cyclic gluing $C_h$ takes $(x_0,\ldots,x_{d-1})$ to $(h x_{d-1},x_0,\ldots,x_{d-2})$ and sends constant to top coefficients. Start with
$$
 Z_0:\quad X^{17}=1,\quad Y=X^6,\qquad
 S_0:\quad v^{17}=-1,\quad u=v^6 .
$$
Let $U_u,V_v$ be the lines of degrees 6 and 3 with the indicated gluing parameters. Take $P,Q$ with splitting and gluing as follows.
$$
\begin{array}{c|c|c}
 &\text{degrees}&\text{gluing}\\\hline
 P &(5,6,6)& C_\eta\\
 Q &(2,3,3,3,3,3)& C_\xi
\end{array}
\qquad
 \eta=-1/\operatorname{Nm} X,\quad \xi=1/\operatorname{Nm} Y .           \tag{1}
$$
Here the norms are determinants of multiplication on the length-17 algebra of marks. Initially $\eta=-1,\xi=1$. For every formal perturbation $Z$ of these marks there is a corresponding family of labels $S$ and an exact resolution
$$
 0\to\bigoplus_S U_u^\vee\boxtimes V_v^\vee
       \longrightarrow P^\vee\boxtimes Q^\vee
       \xrightarrow{\mathcal S} I_Z\to0 .                         \tag{2}
$$
The sum means direct image over the finite algebra, using a perfect coefficient pairing to identify its dual. The dual products defining the first arrow use
$$
 a(X)=(1+\eta^{-1}u^3X,u,u^2),\qquad
 b(Y)=(1+\xi^{-1}v^6Y,v,\ldots,v^5).
$$
These span the maps $P\to U_u,Q\to V_v$ by the top coefficient gluing rules. At general formal marks in every characteristic both sets split into distinct points after extending fields, and each projection of either set separates its points.

At the cyclic fiber, put $\Delta=1-X^5Y^2$. The nonzero entries of the vanishing tensor $\mathcal S$ in (2), with indices starting at zero, are
$$
 \mathcal S_{00}=\mathcal S_{25}=\Delta,\qquad
 \mathcal S_{0j}=(-X)^{j-1}(-X+Y^3)\quad(1\le j\le5),
$$
$$
 \mathcal S_{10}=-Y+X^6,\qquad
 \mathcal S_{20}=-Y\mathcal S_{10},\qquad
 \mathcal S_{11}=-XY\Delta.                                       \tag{3}
$$

## Proof at the cyclic fiber

Write $A$ for the label algebra. In $A$ the two initial lists have first entries $1+vX,1+v^6Y$. Consider the matrix into $A$ with the 18 products as columns. For a dependence with unknown coefficients $s_{ij}$, comparing powers of $v$ forces
$$
 s_{25}=s_{00},\quad s_{0j}=(-X)^{j-1}s_{01}\ (j=2,\dots,5),\quad
 s_{10}=-Y s_{00}-X^5s_{01},\quad s_{20}=-Ys_{10},\quad
 s_{11}=-XYs_{00}
$$
and all other interior entries zero. The remaining equation is
$$
          \Delta s_{01}+(X-Y^3)s_{00}=0 .
$$
These are unit eliminations. Thus the maximal minors generate $(\Delta,X-Y^3)$, which is $(X^{17}-1,Y-X^6)$ on the torus since $Y=X^6$ follows from the first two equations. There is full rank on the coordinate axes and hence at the nodes using gluing. The signed cofactors are (3) up to a common unit. They give the displayed tensor on the product, as is also seen by checking degrees and top coefficients. Elimination followed by the two-entry Koszul presentation proves (2) at this fiber, including when $X^{17}-1$ has multiple roots.

## Lifting

Work first over the formal chart over the integers. The marked algebra has arbitrary monic degree-17 equation for $X$ and $Y$ of degree below 17 in $X$, with the cyclic initial values. The 34 variations are formal parameters. Find the labels by failure of surjectivity of the paired evaluation on $U_u,V_v$. At the cyclic marks use the 18 products in the line section bases starting with $1+uX^6$ and $1+vY^3$. The interior powers give residues $7,\ldots,11,13,\ldots,16,0$. The other columns except $00$ give
$$
    X^j+vX^{j+1}\quad(1\le j\le5),\qquad
    X^6+uX^{12},\qquad X^{12}+uX .
$$
Eliminate down to $X^6$ using units. The two remaining tests can be taken to be
$$
                         u-v^6=0,\qquad 1+u^2v^5=0 .
$$
Indeed $X=(-v)^5X^6$ in the quotient and the last two columns give $X^6=u^2X$. Thus the initial ideal is $(u-v^6,v^{17}+1)$. The same unit elimination works formally, replacing the second test by subtracting a multiple of the first so its initial formula is $v^{17}+1$.

Require both reduced equations to vanish modulo a variable monic degree-17 equation for $v$, with $u$ a variable polynomial of degree below 17. Initially the second remainder has derivative minus the identity in the 17 lower coefficients of the monic equation, and the first has derivative the identity in the coefficients of $u$. This determines the formal label functions integrally. It gives a normalized annihilating functional for the evaluation, taking the residual $X^6$ to one. At the cyclic fiber this is coefficient extraction $[1]_X$ after multiplication by
$$
               \kappa(X)=\sum_{j=1}^{6}(-v)^{6-j} X^{-j}
                                      -v^{-6}X^{-12}.             \tag{4}
$$
This follows from the preceding elimination and remains a nonzero functional over each residue field. The pairing given by $[1]_X$ is perfect by complementary powers and remains so on the formal chart.

We next verify the identities asserting that the product matrix $a_i b_j$ drops rank on the marks, and that
$$
                (\det C_\eta)^6=\operatorname{Nm}u,\qquad
                (\det C_\xi)^3=\operatorname{Nm}v .               \tag{5}
$$
Since the identities have integral formal coefficients it suffices to verify them over $\overline{\mathbb Q}$, as in the construction of [integral-cyclic.md](integral-cyclic.md). There start in the reverse direction with the 17 labels varying freely, taking the roots in (5) near $\eta=-1,\xi=1$. The drops of the product matrix lift uniquely to 17 pairs since the two-entry ideal calculated above has simple zeros in characteristic zero. There are no other drops by properness. The determinant twists cancel by (5), and unit elimination gives (2). We verify that each label gives a nonzero functional annihilating the paired evaluation.

Tensor (2) by $U_u\boxtimes V_v$. In the middle product the two factors have zero first cohomology, by the explicit one-dimensional map spaces just calculated and Euler characteristic one. For the left term all other labels give acyclic degree-zero lines, and the chosen summand has one-dimensional second cohomology. Thus the paired evaluation has cokernel of dimension one. This recovers all original labels by the formal equations. The map from ordered varying labels to marks therefore has a left inverse on equal-dimensional formal spaces and is a formal isomorphism.

To identify the roots in (5), tensor (2) on the second factor by $\nu_*\mathcal O_{\mathbb P^1}(2)$ for normalization $\nu$ and push to the first factor. Tensoring is exact since the marked pairs are smooth and the resolution is locally split elsewhere. The lines of degree $-3$ tensored with this sheaf are acyclic, while $Q^\vee$ tensored with it has a single section and no higher cohomology. It follows that $P^\vee$ is the kernel of evaluation at the first projections with rows given by $1,Y,Y^2$. Its determinant gives $\det C_\eta=(-1)^{17}/\operatorname{Nm}X$. Reversing and using $\nu_*\mathcal O_{\mathbb P^1}(5)$ gives $\det C_\xi=(-1)^{17}/\operatorname{Nm}Y$. These are exactly (1). This proves the rank-drop and determinant identities over the integral base.

For clarity, over the finite label algebra the coefficient of $v^{16}$ gives a perfect multiplication pairing by the monic equation. The determinant gluing of the direct image is computed by norms, so (5) suffices also before splitting. The minors now vanish in the marked algebra. They generate its ideal by Nakayama and flatness of that algebra, with no other support by properness. At every drop a 16-row minor is a unit locally, and the two remaining entries are a regular sequence. This proves (2) in families. The cofactor tensor can be normalized to specialize to (3).

Finally work over an algebraically closed field of any characteristic. The map of formal charts from marks to labels has zero-dimensional closed fiber. With the labels fixed, (5) fixes the two gluings up to nilpotents. On the reduced fiber all marked equations therefore equal the original ones, since the marks must lie on the product-matrix drops and both have length 17. By the complete local argument in [integral-cyclic.md](integral-cyclic.md), the map on rings is finite and injective. Consequently the labels are generically reduced since the general monic equation has nonzero discriminant. The power bases for both projections of each finite scheme persist by openness. This proves the assertions in every characteristic.
