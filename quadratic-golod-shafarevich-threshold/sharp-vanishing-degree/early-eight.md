# Degree twelve on eight generators in every characteristic

**Theorem.** With eight generators and 17 independent homogeneous quadratic relations, the least first zero is **12 over every infinite field**. It is attained on a dense open of the Grassmannian.

The lower bound is [boundary.md](boundary.md). Use the two-step argument of [eight.md](eight.md). The [central test](integral-small.md) now works in every characteristic. We prove the earlier test here by working at the opposite interval $(17/3,6)$ and varying the marks before testing the common perturbation. The earlier and central tests are open conditions, so these specializations can be different.

## 1. A four-site calculation

Let $L$ have degree 8, and $K$ have rank 13 and degree 43. The first three sites use $H^0(L)$, the last $H^0(K)$. In the earlier test of [eight.md](eight.md) make the additional change of basis $1+tT$ at the first site, as well as the one there at the third site. The outer bonds now have no perturbation. The middle one uses
$$
                      x_i(1+tT)\otimes y_i(1-tT)
$$
through first order. These are invertible changes of coordinates on the four-site equations.

With $C=L$ at the left or $C=K$ at the right let $F_C$ be the modification of $H^0(C)\otimes L$ by evaluation on $C$ at the input coordinate $z$ followed by restriction at the output coordinate $w$. Write $F=F_L$ and $G=F_K$. The two orders of the marks are $(z,w)=(X,Y)$ and $(Y,X)$, with the scale convention below. The sections of $F,G$ are the two outer-bond kernels. Their ranks and degrees are $(8,47)$ and $(43,123)$.

Use the [opposite resolution](early-eight-resolution.md), with $P,Q$ of ranks 3 and 6 and degree 17, and $U_u,V_v$ the paired lines of degrees 6 and 3. Suppose at separated general marks we have
$$
 \dim\operatorname{Hom}(P,F)=5,\quad \dim\operatorname{Hom}(Q,G)=7,
 \quad \dim\operatorname{Hom}(F,U_u)=1,\quad
 \dim\operatorname{Hom}(G,V_v)=6                              \tag{1}
$$
for every label. Riemann–Roch and duality then give vanishing of $H^1$ in the first two section problems and vanishing of $\operatorname{Hom}(U_u,F),\operatorname{Hom}(V_v,G)$. Also $H^1(F)=H^1(G)=0$, since a map to the structure sheaf would compose with a nonzero section of $P$ or $Q$. The two outer kernels thus have dimensions 47 and 123 as required.

Tensor (2) of the resolution by $F\boxtimes G$. Its left term has only second cohomology and its middle term only sections. Consequently the ordinary joining map has kernel
$$
               \operatorname{Hom}(P,F)\otimes\operatorname{Hom}(Q,G)
$$
of dimension 35 and cokernel of dimension $17\cdot6=102$. Its kernel embedding uses the vanishing tensor $\mathcal S$ of the resolution. To test the derivative against the cokernel it suffices to use any annihilating functionals. For each label take maps $F\to U_u,G\to V_v$, compose with them at the marked points and apply the functional (4) of the resolution or its lift. These annihilate the ordinary join. We prove rank 35 on these tests. This proves the required open rank condition for the doubled matrix as in [eight.md](eight.md).

## 2. Two auxiliary parameters

Use the rational nodal cubic, $L$ of gluing 1 and $K$ with floor-increment splitting and cyclic gluing of parameter 1. All input evaluations are surjective by the free interior powers. Use a physical scale $\rho$ on the second chart, so the marks on the single cubic are $(X,\rho Y)$ and the resolution uses chart coordinates $(X,Y)$. Take $\rho$ generic near 1. This separates the projections from each other. Scaling back on either copy of the curve is an isomorphism. In local polynomial frames it only changes constants, including the gluing parameters by units, and becomes the identity at $\rho=1$.

Use a separate mark parameter $e$ with the following first-order motion in the fixed algebra $B$ of the initial marks.
$$
 B=k[x]/(x^{17}-1),\qquad
 X=x\big(1+e(x^3+x^9)\big),\qquad Y=x^6\pmod {e^2}.             \tag{2}
$$
There are no divisions by 17. For example this is a perturbation in the chart of the resolution because $1,X,\ldots,X^{16}$ remain a basis. Allow arbitrary higher perturbations starting in order two, in particular to pass to general formal marks and labels. One may add independent variables times $e^2$ to all 34 chart coordinates. This preserves generic nonvanishing of any nonzero formal function, by translation in the complete ring followed by the injective substitution multiplying these independent variables by $e^2$. Initially the label algebra is $A=k[v]/(v^{17}+1)$ with $u=v^6$. For the local tests its power bases and those of $B$ are used throughout.

The order of limits matters. Compute the leading coefficient in $e$ with $\rho$ still generic. Then take the uniform collision limit $\rho\to1$ in its entries after clearing a common pole. The section and residue systems of the next two sections have no pole at $\rho=1$.

## 3. Two systems on each side

The following is the coordinate description of the verifier [early_eight.py](early_eight.py). Use local parameters $(p,q,a,c)=(6,3,8,1)$ or $(3,6,43,13)$, with $p$ the label-line degree, $q$ the rank of the bundle $P$ or $Q$, and $a,c$ the degree and rank of $C$. Write $g=u$ or $v$. At $\rho=1,e=0$, $z=w^q$, $w^{17}=1$ in both orders. Put $d=8-p$ and denote the section matrix of the input by $C(z)$ as well. A term $(i,b,k,m)$ in **cyclic** means $m z^b$ in component $i$ and basis column $k$.

**Section system.** For a map $P\to F$ or $Q\to G$ take $q$ vector polynomials $f_j(w)$ with $a$ entries and degrees at most $d+[j=0]$ starting with index zero. The tops are the preceding constant vectors in cyclic order, with multiplier $-1$ at index zero on the left and $1$ on the right. This follows by taking the dual gluing times that of $L$. Impose
$$
                            C(z)f_j(w)=0\quad\text{in } B .
$$
The variables are the $q$ constant vectors followed by the free interior coefficients.

**Residue system.** For a map $F\to U_u$ or $G\to V_v$, use a row vector $R$ of length $c$ in $B$ with coefficients in the label algebra. The map is specified by the functional $[1]_x R$ on imposed values, where $[1]_x$ takes the constant in the initial power basis. Its equations are
$$
 [1]_x R C(z) w^i=0\quad(1\le i<d),\qquad
 [1]_x R C(z)(g+w^d)=0 .                                       \tag{3}
$$
Indeed these say the functional kills evaluation of $H^0(C)\otimes H^0(Lg^{-1})$, using $g$ also to denote the line. This is the exact dual description of the desired map by Serre duality on the modification sequence, since the line $Lg^{-1}$ has positive degree. With scale changes use the corresponding unit multiples of the two terms. At $e=0$ use powers of $w$ as the initial basis of $B$ for the row, equivalent to powers of $x$ by permutation. Expand $R$ in powers of $g$, with $u^{17}=1$ on the left and $v^{17}=-1$ on the right.

Here are two details on the normalization of this description. Write the meromorphic map on the output chart as $D(w)/H(w)$, where $H$ cuts out the projection of the imposed marks and $H(0)=1$. At the cyclic data $H(w)=1-w^{17}$, and $D$ has degree at most $17-d$. Use negative residues with the differential $dw/w$ for $[1]_x R C(z)$. At the cyclic marks this gives exactly
$$
                           D(w)=R C(z)\pmod {w^{17}-1}.           \tag{4}
$$
One may check this over characteristic zero by averaging, then over the integers by the identity on the monomial bases. Equivalently the sum of residues at the divisor for a polynomial numerator reduces by $w^{17}=1$ and is the negative constant by the residues at zero and infinity. The residue pairing is perfect on the whole divisor, as holds directly by complementary powers and persists under deformation. For the moving marks use the fixed coefficient pairing transported from $B$. In every case the residue theorem and $\deg D<\deg H$ give
$$
                          D(0)=[1]_x R C(z).                      \tag{5}
$$
In particular there is no extra derivative of an interpolation weight in (5). The rational rows represent the bundle maps precisely when the polar parts factor through the imposed quotient and the gluing holds. This is also obtained by splitting the quotient at the divisor, with the residue pairing identifying the polar parts with its dual.

## 4. Why the coefficient calculation lifts

The following sizes and ranks are checked over the integers. In the residue rows the first two columns of the table are the **unexpanded** sizes. Their expanded sizes and ranks are multiplied by 17.

| Side and system | Rows | Columns | Initial rank | Initial expanded kernel | Initial expanded cokernel |
|---|---:|---:|---:|---:|---:|
| Left section | 51 | 56 | 49 | 7 | 2 |
| Left residue | 16 | 17 | 15 | 34 | 17 |
| Right section | 1326 | 1333 | 1307 | 26 | 19 |
| Right residue | 215 | 221 | 212 | 153 | 51 |

For each of the four initial matrices the verifier finds the displayed matching number on the row and column incidence graph of nonzero terms. Augmenting paths are used until a maximum matching is obtained. The matching number bounds rank from above by the determinant expansion. For the expanded residue matrix multiply the bound by 17, for instance by using a minimum vertex cover in the original bipartite graph. Elimination with pivots $\pm1$ certifies equality for the expanded matrices, giving integral kernel and dual cokernel bases by free variables. The code checks the original equations. These upper bounds also hold with arbitrary changes to the gluing constants and the label multiplication matrix, since the scalar or block support is unchanged.

There is a further useful consequence of the matchings. For a column that is in every maximum matching, the kernel has zero coordinate there. Deletion drops the upper bound by one, or by 17 for a whole residue block, so this follows at full matching rank. The verifier repeats the matching test after deleting each relevant column. The only possible indices in $f_0(0)$ are
$$
        \{1,2,6,7\}\quad\text{and}\quad
        \{19,21,26,28,33,35,40,42\},
$$
respectively. For each term $m z^b$ of $C(z)$, the only residue block contributing to (5) at the cyclic fiber is its input component and exponent $-qb$ modulo 17. The code checks that the possible indices in (5) are disjoint from the preceding sets. Thus the ordinary scalar
$$
                         N=D(0) f_0(0)                           \tag{6}
$$
vanishes on **all** initial kernel pairs. This scalar is exactly the composition into the indicated line, expressed in the basis $a$ or $b$ of the resolution, since their zeroth entries start with one.

The matching argument applies also with the marks fixed and the other parameters varying formally, by the same invertible minors. Thus all initial kernels lift for these variations, and (6) stays identically zero for them. In particular, for the first obstruction of the systems and the first coefficient of (6), the variations of the label equation, line gluings and cyclic gluing constants may be omitted. For the obstruction this follows by differentiating the lifted identities. For (6), the contribution of the corresponding first-order lifts is zero by differentiation, and adding any old kernel solution to a lift has no effect by the disjoint supports. This argument works at generic $\rho$ near 1 and at the limit. The scalings change only nonzero factors at the fixed marks and preserve the incidence graphs.

It remains to differentiate the factors $z^b w^i$ in the two systems according to (2). In a left system multiply the cyclic term by $b(x^3+x^9)$, in a right system by $i(x^3+x^9)$. For $x^t$ this shifts an output power by $3t$ or $t$ in the left or right section system, respectively. In the residue systems it shifts the selected power of the unknown row by the negative of this increment because the constant is extracted.

Let $M_0,M_1$ be the resulting coefficient matrices and $X_0,Y_0$ the verified bases of the kernel and the kernel of the transpose. The four matrices $Y_0^t M_1 X_0$ have sizes
$$
                 2\times7,\quad17\times34,\quad
                 19\times26,\quad51\times153 .
$$
The code exhibits an integral left inverse of each transpose by Hermite reduction and checks the product. This proves surjectivity in every characteristic. For the kernel vectors used subsequently it also checks $M_0 v_0=0$ and $M_0v_1+M_1v_0=0$. The optional basis shortening in the code is used only to supply short integer solutions of the verified equations.

In detail, elimination on an invertible initial minor leaves a residual matrix $e(J+O(e))$ where $J$ is the first obstruction in the indicated bases up to invertible changes. The verified surjection shows that any initial vector in its kernel lifts to an actual formal solution, using a unit minor after dividing the residual matrix by $e$. This proof also lifts the data from $\rho=1$ to generic $\rho$ near 1, since all initial ranks are constant there and the first obstructions remain surjective. The computed $v_1$ need not be the next coefficient of that actual lift. The difference belongs to the initial kernel after accounting for the separately omitted parameter variations, and hence does not affect the first coefficient of (6). The resulting dimensions are $5,17,7,102$ in expanded coordinates. The section systems have full row rank and the residue systems have full row rank over the label algebra, proving (1) on passing to general marks.

## 5. The derivative and the two integer minors

Let $N_L^{(1)},N_R^{(1)}$ be the coefficients of $e$ in (6). Using (5) the code **correction** computes these by differentiating $R$, $C(z)$ and $f_0(0)$. Here the input term changes on the left by (2) and has zero variation on the right. By the preceding section these are the actual first coefficients in the limit $\rho=1$.

For the varied factors use (3) and (4) of [early-eight-resolution.md](early-eight-resolution.md) and (4) above. In the following formulas all factors are at the cyclic fiber after taking the scale limit. The $f$ and $D$ on each side are the initial terms of the lifted solutions. Write $a_i,b_j$ for the components of the two maps to lines in the resolution. Set
$$
\begin{aligned}
 M_L={}&[1]_x\,\kappa(X)\sum_{i,j} b_j(Y)
       D_L(X)\operatorname{ev}_X T\big(\mathcal S_{ij}(-,Y)f_{L,i}(-)\big),\\
 M_R={}&[1]_x\,\kappa(X)\sum_{i,j} a_i(X)
       D_R(Y)\operatorname{ev}_Y T\big(\mathcal S_{ij}(X,-)f_{R,j}(-)\big).
\end{aligned}
$$
Use the single matrix $T$ for eight in [integral_small.py](integral_small.py) in basis $1+t^8,t,\ldots,t^7$. It acts componentwise. The products inside $T$ have degree at most eight, and the coefficient of degree eight is determined by the constant coefficient. In **omega** and **matrices** these expressions are expanded by monomials. The initial nonconstant entries of the line maps are $u^i=v^{6i}$ or $v^j$, with zeroth entries $1+vX$ and $1+v^6Y$.

To see the formula for the full derivative, start with the middle kernel tensor $\mathcal S$ composed with the two section maps. When $T$ is used on the left, composition on the right gives $N_R b_j(Y)$. The left is evaluated after applying $T$, and the meromorphic map then contributes $D_L$ divided by the imposed divisor polynomial. The other term has the opposite sign and the exchanged roles. Since $N_L,N_R$ vanish initially, the first coefficient in $e$ uses only the initial values of the other factors. At this step the poles cause no difficulty since $\rho$ is still generic. The imposed polynomial at the left evaluation point is $1-\rho^{-17}$ and at the right is $1-\rho^{17}$. Multiplying by $1-\rho^{17}$ and taking the limit gives the same sign on both terms up to a common minus. This is a rational-function identity even in characteristic 17. Therefore the tested entries are
$$
               [1]_v\big(M_L N_R^{(1)}+N_L^{(1)} M_R\big).       \tag{7}
$$
All products preceding extraction take place in the label algebra. In particular the signed wrap is $v^{17}=-1$. Extraction can be transported in the power basis to the general labels. There it is a linear combination of their evaluations. Similarly the initial marked functional (4) of the resolution is the specialization of the lifted annihilator. Thus a full rank in (7) proves the required rank for the true derivative by lifting a minor, regardless of dependencies among the output tests.

The matrix in the verifier has 35 rows from pairing the five left section vectors with the seven right ones, and $17\cdot102$ columns from pairing all the expanded residue solutions. Its orientation is the transpose of the obstruction test. Use first the pivot columns modulo 2, then those modulo 3, in the original order. The two resulting integer determinants have gcd **one**. The code checks the integers directly, with arbitrary-precision entries throughout (NumPy object arrays for the correction). The full transcript includes both selections and both determinants.

~~~
python3 early_eight.py
~~~

This proves the earlier comparison in every characteristic. In particular the possible excess in the ordinary kernel right at the cyclic marks has not been used to infer the general kernel dimension. That dimension follows from (1) after moving the marks, and (7) supplies 35 independent tests on it.

## 6. Conclusion

All the rank conditions just proved hold on returning to honest separated nodal data and then smoothing, by the doubled-matrix criterion and the deformation argument of [eight.md](eight.md). More explicitly the generic ordinary rank is $5781-35$ by its slope calculation on the smooth fiber. In the specialization above we have that ordinary rank and the doubled rank $2(5781-35)+35$. Thus the required ordinary and doubled rank lower bounds are open and give injectivity at the general smooth data. The numerical type $(13,43)$ is coprime, so $K$ gives the desired general $\Theta=L K^\vee$ of slope $61/13$.

The [endpoint change](endpoint-lattice.md) from that earlier test bounds the modified maximum at length four by $61/13$ on both sides. At length five the bound $206/47<57/13$ and the length-six cohomological conditions are as in [eight.md](eight.md). Apply [integral-small.md](integral-small.md) to the central join. All three open conditions can hold on the same data, using reversal and $-T$ on the right. Over the fraction field we have a single relation space
$$
             \langle x_i(1+tT)\otimes y_i : 1\le i\le17\rangle
$$
at every bond. This proves the degree-12 full rank. Independence, the lower bound and specialization of a nonzero polynomial on an infinite field follow from [boundary.md](boundary.md). This proof does not require the geometric parameters to have rational points over any given finite field.
