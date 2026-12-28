# Separating the extra columns for unequal degrees

Use [unequal-graph.md](unequal-graph.md) and [unequal-lift.md](unequal-lift.md) in characteristic zero. The left pair of degrees is $p,q$ with $|p-q|=1$, and the right uses $q,p$. Choose $A,A'$ on the respective sides in the range of the lifting lemma. Write $c=q-A$, $c'=p-A'$, $H=A-1$, $H'=A'-1$, and use the two index sets $\mathcal I,\mathcal I'$ of (1) there. In the following sufficient criterion put
$$
                   Z=\max(H,2H'),\qquad T=\lfloor q/2\rfloor+20.
$$
Assume
$$
\begin{gathered}
 (p+q+T+1)A\le r-2q,\qquad H'\le q/3,\\
 |\mathcal I|-2\ge\lceil H/2\rceil,\qquad
 |\mathcal I'|\ge Z+100 ,
\end{gathered}                                                       \tag{1}
$$
and assume each of the two intervals of each index set has length at least 100. The numerical margins here are chosen for convenience.

**Reduction.** It suffices to prove injectivity on the $r$ primary-primary columns in the cyclic uniform collision limit, using all $p$ coordinate rows in each left block of $\mathcal I$ and all $q$ in each of the last 100 right blocks of $\mathcal I'$. The test on those columns uses the single physical endomorphism $a\mapsto g_0 a(0)$ for any interior polynomial $g_0$. A success for that test implies injectivity on all $rAA'$ columns of the general smooth comparison.

## Projection on the right

Take the two transverse parameters as in the lifting lemma. First keep the right graph exact with the left parameter general, then pass also to the cyclic limit. Use the same ordinary kernel and dual cokernel calculation as at the start of [graph-separation.md](graph-separation.md), now with the separate ranks and line degrees. On the general fiber $H^1$ vanishes on the two line twists and $\operatorname{Hom}(U,F),\operatorname{Hom}(V,G)$ both vanish by the lifted row dimensions. The $rAA'$ columns are tested by the formula
$$
                     M_i(f)\otimes N'_i(f')-N_i(f)\otimes M'_i(f').
                                                                    \tag{2}
$$
As there, the tests specialize regularly for disjoint lists. Use a common physical endomorphism
$$
           a\longmapsto \lambda\,g_0\,a(0)+
                            \sum_{h=1}^Z g_h a(z_h),                \tag{3}
$$
for distinct nonzero points $z_h$ and interior polynomials $g_h$.

With the right graph exact, its high sections are $f'=R(y)P(y)$, $P$ supported at exponents $1,\ldots,H'$. Their ordinary compositions vanish and their varied ones are in the sum of the $Z$ right spaces $\operatorname{im}\Lambda_{z_h/\rho}^\vee$, with physical coordinates $X,\rho Y$. On the limiting lifted tests these $Z$ spaces are independent and each has dimension $q$ for general points. Indeed the row variables in each of the $q$ coordinates allow evaluation of all monomials with exponents in $\mathcal I'$ by the lifting lemma. A matrix of distinct monomials at general distinct points has maximal rank, by independence of the monomials as functions and successive choice of evaluations. The same surjectivity holds prior to the limits.

Project modulo these spaces, equivalently restricting the right tests to the common evaluation kernel. These rows lift by the surjectivity just proved. On taking all $z_h$ to zero at a common speed with general ratios, this kernel contains in the limit every row in the last 100 blocks of $\mathcal I'$. To see this first work just on the indicated monomial row spaces. For $z_h=\epsilon b_h$, solve for the coefficients on the first $Z$ exponents in increasing order using the invertible evaluation matrix on the $b_h$. The coefficients needed to correct any higher monomial tend to zero, since the powers of $\epsilon$ there are strictly higher. This proves the assertion for the stated blocks by (1).

All the following rank checks are open conditions. In particular the unprojected right high group can use different limits in the $z_h,g_h$ than the right-primary group after projection. The leading tests in the latter group use the same limiting right row blocks. Take $\rho\to1$ from the disjoint cyclic lists after clearing the common simple pole as in [graph-separation.md](graph-separation.md). At each collision $Y$ the two pole factors on the two sides are constant up to a common nonzero scalar on each side. The point weights in $\kappa$ were specified in [unequal-graph.md](unequal-graph.md).

## Rank of the unprojected right high group

On the exact right graph choose the left parameter general on the opposite graph, which is possible by varying its higher coefficients as permitted in the lifting lemma. The consecutive-moment result of [unequal-graph.md](unequal-graph.md) gives $A$ separate copies of the moments $u^{-j}$ for $0\le j<T$ in the ordinary left factor, in suitable separate bases for each label. Thus it suffices to check rank on the right high columns paired with these powers of the varying gluing parameter. This last rank can be checked at the cyclic limit. Since the right evaluation spaces are independent, their coordinates for each $h$ can first be read separately and then specialized, even at limits where evaluation points approach one another.

After the uniform collision limit let $l\to\infty$ in the right varied functionals, choosing rows that read the $q$ individual entries of $\Lambda_z$ for the indicated point. The cyclic coordinate rows in (1) of the lifting lemma at block zero suffice to read the single contribution once the different evaluation spaces are separated. Only target component zero remains in the residue. The resulting entries are (2) of [odd-moments.md](odd-moments.md), with $U=-1/u$, times $P(z)$. Indeed the pole at $Y$ uses the pair $s=Y^{-q}$, weight $Y^{-1}$ and section value $(Y-z)(-z)^j$ in component $j$ of the auxiliary input. The first component of $\kappa_s^t a_u$ after removing the weight is $P_q(t)$ with $t=U/Y$, and
$$
        s_i(Y^{-q},z)=P_p(-t^q)(1+v z^q)
                        +(1-1/t)\sum_{k=1}^{q-1}(z/(Yt))^k .
$$
Using $P_q(t)(1-1/t)=t^q-t^{-1}$ gives the formula.

Use $H'$ evaluation points for the first group in Lemma 1 of [odd-moments.md](odd-moments.md) and $H'$ for the second, with other outputs zero for this check. Here is the detail required because all the columns involve the *same* polynomial $P(z)$ at different points.

For the first group take $z=\epsilon b_h$ with fixed distinct nonzero $b_h$ and put $L=\lfloor q/2\rfloor$. Choose instead of the simple $Y^q$ output the interior polynomial $g_z$ specified by
$$
           (1-z/Y)g_z(Y)=Y^q+z^L Y^{q-1}-z^q-z^{L+q-1}.
$$
The right side vanishes at $Y=z$. At $d>0$ except $d=q-1$ when $p=q-1$, the result in the cited (2) is the same nonzero multiple of $U^{pd+q}$ as in the lemma, up to terms of order at least $L$ in $z$. At $d=0$ the leading part is
$$
              z U^{q-1}\sum_{k=0}^{q-2}(z/U)^k .
$$
In the exception $d=q-1$, $p=q-1$ the $Y^q$ term contributes zero and the $Y^{q-1}$ term gives
$$
             -z^{L+1} U^{-2}\sum_{k=0}^{q-2}(z/U)^k ,
$$
up to a nonzero common scalar. These assertions follow from the two boundary residues $q,-1$ in the proof of that lemma. The remaining constant-in-$Y$ terms have order at least $q$. Divide the last two displayed rows by their respective initial powers of $z$ and multiply by $1-z/U$ by subtracting $z$ times the preceding moment. This uses moments $1\le j<T$ on those two rows. All initial power rows now agree with the lemma modulo terms of order at least $H'$ in $z$, since $q-L-1\ge H'$. The rows with one fewer shift still cover the entire indicated set (3) of that lemma.

For each such row the first $H'$ coefficients of its product with $P(z)$, in positive degrees, are therefore just the same power tested on each of the $H'$ coefficients of $P$. They are obtained in the limit by inverting the Vandermonde on the $b_h$ and dividing out the appropriate powers of $\epsilon$. This gives all the baseline moments (3) separately on each coefficient. For the second group use distinct roots of $z^q=\zeta\ne0$ and the outputs given in Lemma 1. The equations (4) there are independent of the chosen root modulo the baseline moments. Since evaluation of $P$ at these $H'$ nonzero distinct points is invertible, (4) holds for each coefficient separately. That lemma now proves full rank. This proves independence of all the right high columns on the exact right graph before the cyclic limit.

## Projected right-primary columns

After the right projection pass to the cyclic data. For the leading minor in $\lambda$ of (3) rescale each primary-primary column by $\lambda^{-1}$ and send $\lambda\to\infty$. On the left high columns the first summand of (3) contributes zero since the high section vanishes at zero and its ordinary composition is zero. The primary-primary columns now use just $g_0$. At a collision, for each fixed pair of internal row indices $d,d'$ their entire dependence on the left and right block indices $j,j'$ is the common factor
$$
                   (t^{-p})^j(t'^{-q})^{j'},\qquad
                       t=-u/l,\quad t'=-v/l .
$$
Indeed in the residue formula for a component, shifting the block by one shifts the evaluated component of $f(0)$ by $t^{-p}$, independently of any internal wrap. The same holds on the right.

Put $s=p-q$. Since $p^2\equiv s q\bmod r$, the product $t^{-p}(t'^{-q})^s=l^{p+s q}$ is independent of the label. Thus the row at $(j,j')$ minus $l^{-p-s q}$ times the row at $(j+1,j'+s)$ kills **every** primary-primary column. Use every $j$ with $j,j+1\in\mathcal I$ and the middle 98 of the retained 100 consecutive $j'$. One may take these differences on the limiting tests after $z_h\to0$, or already before it on the primary columns using the projections as detailed next.

For the latter specialization the left high rank needs the dependence on small $z_h$. Work after the cyclic and uniform collision limits with the right evaluation-kernel rows corrected by the first $Z$ monomials as above. The corrected rows do not in general have consecutive block factors. To make the cancellation exact, choose the correction for each $j'$ and then use its translate by $s$ for the second row. This is possible using consecutive pairs of exponents of $\mathcal I'$: the translated polynomial is in the evaluation kernel since it is a monomial multiple, or quotient by one power when $s=-1$. There are at least $Z$ earlier such pairs for each of the middle rows used if we restrict to, say, the last 50 interior rows of the retained interval, by the two-interval description and (1). Their coefficients still vanish in the limit. Consequently the cancellation is exact before taking limits in the $z_h$.

In the surviving high terms the ratio from the shifted row after the normalizing scalar is $(-z_h)e_q l^{-p}v^{-s q}$ because the high evaluation carries $(-z_h)^j$ in place of $(t^{-p})^j$. It tends to zero as $l\to\infty$. Equivalently first let $z_h=\epsilon b_h$ go to zero at fixed $l$, divide the high rows by $\epsilon^j$ and then let $l\to\infty$ after normalizing the retained right monomial rows. The lower right corrections disappear at fixed $l$. For this rank check take only $H$ nonzero outputs, at $H$ distinct points, and choose the high column basis by interpolation there before taking limits.

The remaining left entries for point $h$ are, up to row scalars,
$$
                  b_h^j L_d(g_h;V),\qquad V=-v ,
$$
where (5) of [odd-moments.md](odd-moments.md) is used. Indeed at $z_h=0$ the section factor is $P_q(-uY^p)$, the first component of the cokernel block after removing the weight is $P_p(-Y/v)$, and the power at the pole is $Y^{qd+1-p}$. The right ordinary rows give the powers $V^{d'-qj'}$ for $0\le d'<q$, a consecutive interval of length at least $24q$.

Group the $H$ points into pairs and possibly one singleton. In the last displayed matrix take the two $b_h$ in each pair equal by a further limit, with the common values general and distinct across groups. The number of available $j$ is $|\mathcal I|-2\ge\lceil H/2\rceil$, so the power matrix on the groups has full column rank. This isolates each group separately. Choose the two polynomials of Lemma 2 of [odd-moments.md](odd-moments.md) in each pair, and the first polynomial for any singleton. That lemma proves rank $rH$ on the left high columns in the rows killing the primary-primary columns.

Finally the primary test stated in the reduction is a test of rank $r$ on the projected columns alone by the limit of the right evaluation-kernel rows. The left high rank just proved uses exact annihilators of those columns. These open conditions hold simultaneously if the primary test succeeds. Then the entire projected right-primary group is independent, and remains so at the general point of the exact right graph by openness. The unprojected right high group already proved independent lies in the kernel of that projection. Lift off the exact graph using [unequal-lift.md](unequal-lift.md) and smooth as in [comparison.md](comparison.md). The slope inputs $p+1/c,q+1/c'$ are admissible by numerator less than $r$. The interval inequalities are strict by $A,A',B,B'>0$, where $B'=qc'+1-pA'$. Thus the general smooth kernel has the expected dimension and the doubled-rank argument proves the reduction.
