# Exact interpolation obstructions and resolutions of point ideals

In this file the surface is $X=E\times E$ with $E$ as in [general-characteristics.md](general-characteristics.md), in arbitrary characteristic. Take $r\ge2$ and **general** distinct pairs $Z\subset X$ of cardinality $r$. The following sharpens the criterion for the elliptic model. It concerns this model alone.

## Statement

Suppose $I=(p/q,u/v)$ is an inclusion-maximal open interval among the positive Farey neighbors
$$
        uq-pv=1,\qquad r\mid p\ \text{or}\ r\mid u ,
$$
and meets $(1,r)$. Put $g=\gcd(p,r)$, $e=r/g$, so $\{g,e\}=\{1,r\}$. Then $I_Z$ admits a resolution
$$
 0\longrightarrow \bigoplus_{j=1}^g U_j^\vee\boxtimes V_j^\vee
  \longrightarrow \bigoplus_{i=1}^e P_i^\vee\boxtimes Q_i^\vee
  \longrightarrow I_Z\longrightarrow0                         \tag{1}
$$
where the four types of bundles on $E$ are stable with these invariants.

| Bundle | Rank | Degree |
|---|---:|---:|
| $P_i$ | $q$ | $p$ |
| $Q_i$ | $u/e$ | $gv$ |
| $U_j$ | $v$ | $u$ |
| $V_j$ | $p/g$ | $eq$ |

Consequently paired evaluation at slopes $x,r/x$ is generically invertible **exactly** when $x\in(1,r)$ is admissible in [general-pairs.md](general-pairs.md). More precisely for a semistable bundle $F$ of slope $p/q<x<u/v$, the upper slope after the elementary modification
$$
 G(F)=\ker\left(H^0(F)\otimes\mathcal O_E\to
                 \bigoplus_{(z,w)\in Z} F_z\otimes k_w\right)
$$
is exactly $-rv/u$. In fact
$$
 G(F)\simeq
 \bigoplus_i H^0(F\otimes P_i^\vee)\otimes Q_i^\vee
 \ \oplus\
 \bigoplus_j H^1(F\otimes U_j^\vee)\otimes V_j^\vee .            \tag{2}
$$
Indeed tensor (1) with the pullback of $F$ and push to the second curve. The indicated groups are the only possible nonzero ones by the strict inequalities. The first direct sum is the subobject, and the extension splits by Serre duality since $-rv/u>-rq/p$. Both groups have positive dimensions by Riemann–Roch. Tensoring with a stable bundle of slope $r/x$ gives sections from the first summand. Together with [general-characteristics.md](general-characteristics.md) and Farey nesting this gives the exact interpolation assertion.

## Case $r\mid u$

For $P,Q$ stable of the indicated types the bundle $P\boxtimes Q$ has Euler characteristic $pv=qu-1$, while evaluation at $Z$ has target dimension $qu$. Some degree-zero twist has a section vanishing at $Z$. Indeed otherwise the Poincaré transform of $(P\boxtimes Q)\otimes I_Z$ would be a line bundle shifted by $-1$ by fiberwise injectivity and vanishing of higher cohomology for the positive exterior product. Its self-Euler characteristic would be zero, whereas the original one is $-2r\operatorname{rk}(P\boxtimes Q)^2$. Absorb that twist in $P,Q$.

At the mediant $\mu=(p+u)/(q+v)$, with $\nu=r/\mu$, take any stable elliptic bundles $F,B$ of these two slopes and minimal ranks. Here $\gcd(p+u,r)=1$. There are injections $P\to F$, $Q\to B$. In both cases the difference of cross products of degrees and ranks is one and the source has smaller rank. Hence a nonzero map exists by Riemann–Roch. A smaller-rank image would have slope strictly between the two by stability, impossible for Farey neighbors. These injections carry the nonzero vanishing section into $F\boxtimes B$. Thus paired evaluation fails generically at this mediant.

Use the proof of [general-characteristics.md](general-characteristics.md) at the mediant, through the dimension estimate for the two cohomology sheaves. The interval found in the numerical obstruction has to be $I$ itself. Indeed no smaller neighboring interval can contain the mediant strictly, and no larger forbidden one is allowed by maximality. We obtain
$$
 \operatorname{ch}(\Phi^{-1}K)=(uq,-\operatorname{diag}(pu,rqv),rpv),\qquad
 \operatorname{ch}(\Phi^{-1}J)=(pv,-\operatorname{diag}(pu,rqv),ruq)
$$
with $K,J$ the kernel and cokernel on the parameter surface for $I_Z\otimes M$, $M$ general in $\operatorname{Pic}^0(X)$. The gcds of the two classes are respectively $r$ and $1$. The finite-length parameter count (4) there also proves that the length-$r$ class is represented by $r$ **distinct** support points, since fewer would lower the dimension bound strictly. Therefore $K$ is a direct sum of $r$ stable exterior products, while $J$ is a single stable exterior product.

The inverse images of these summands are exactly $P_i^\vee\boxtimes Q_i^\vee$ and $(U_1^\vee\boxtimes V_1^\vee)[2]$ respectively, with the stated ranks and degrees. To see this, the vector identities follow by multiplying the entries in the table. In the forward direction the first type has positive slope difference on each factor when paired at $\mu,\nu$, and the second type has negative slope difference on both. Thus the transforms are stable exterior products in degrees zero and two respectively. These types exhaust the stable exterior products with the transformed primitive vectors by elliptic equivalence, or by the bijections of simple objects of the corresponding fixed-slope categories. Apply the inverse transform to $K\to\Phi(I_Z\otimes M)\to J[-1]$ and take cohomology. This gives (1) after absorbing $M^{-1}$ into the exterior factors.

## Case $r\mid p$

We first prove a small symmetry of maximal intervals. The interval
$$
                            (p/u,q/v)                            \tag{3}
$$
also lies in $(1,r)$ and is maximal. In fact $q>v$, since otherwise subtracting the lower column from the upper gives a larger forbidden interval. The exceptional case $q=v=1$ cannot occur here. Thus $p>u$ by the determinant and $r\mid p$. Also $p<ru$, since otherwise one could subtract $r$ copies of the upper column from the lower to get a larger forbidden interval, with equality impossible since $u>1$ and $\gcd(p,u)=1$. Hence $1<p/u<r$. No integer lies inside (3), and $q$ is prime to $r$, so $q/v<r$.

For maximality encode the original interval by $A=\left(\begin{smallmatrix}u&p\\v&q\end{smallmatrix}\right)$. A nonnegative determinant-one integer matrix is a word in the unit lower and upper triangular elementary matrices with off-diagonal entry $1$. This follows by subtracting the smaller column from the larger. For positive matrices its positive proper prefixes encode the strictly larger positive Farey intervals containing the given one. The operation
$$
     \begin{pmatrix}a&b\\c&d\end{pmatrix}^{\dagger}
                              =\begin{pmatrix}d&b\\c&a\end{pmatrix}
$$
reverses the word. Suppose $A^\dagger=BC$ with $B$ a positive forbidden prefix and $C$ nonidentity. In $A=C^\dagger B^\dagger$ the upper right entry is zero modulo $r$. One entry of the last column of $B^\dagger$ is zero and the other is a unit modulo $r$. Hence one entry of the first row of $C^\dagger$ is zero modulo $r$. If $C^\dagger$ is positive this contradicts the original maximality. A pure positive power of the lower elementary matrix would force both original endpoints below one. A pure power of the upper one would have exponent divisible by $r$, putting both endpoints above $r$. This proves maximality. Both endpoints of (3) are consequently admissible.

Choose stable $P,Q$ and $r$ general pairs $U_j,V_j$ with the stated invariants. Form the map on the left of (1) by using a nonzero exterior product in each column. Each Hom on the two curves has dimension one by the determinant condition and Riemann–Roch. We show that its rank drops only at finitely many points.

For fixed $P$ let $\mathcal U$ be the universal family of the $U_j$, with parameter varying freely, and $\Psi$ the elliptic transform defined by it. The bundle $D=\Psi(P^\vee)$ is a line since $uq-pv=1$. At $x\in E$ the stable bundle $A_x=\Psi(k_x)\otimes D^\vee$ on the parameter curve has rank $v$, and
$$
          H^0(A_x)=\operatorname{Hom}(P^\vee,k_x)=P_x .
$$
This uses full faithfulness and the two degree-zero cohomological positions. In particular $A_x$ has degree $q$, and its determinant runs isomorphically through its parameter curve by the elliptic kernel description. The evaluation of $A_x$ at the point representing $U_j$ is precisely the map $P_x\to (U_j)_x$ up to the chosen line trivialization, by functoriality. On the second factor the same argument gives $B_y$ of rank $p/r$, degree $u$ with sections $Q_y$. Thus the dual matrix at $(x,y)$ is evaluation of $A_x\boxtimes B_y$ at the $r$ chosen parameter pairs.

For general $x$, $G(A_x)$ with those parameter pairs is semistable of slope $-rv/q$ by the admissible upper endpoint in (3). Therefore $G(A_x)\otimes B_y$ has no first cohomology for **all** $y$, because $ru/p>rv/q$. This is exactly surjectivity of the dual evaluation, by the evaluation sequence and surjectivity at individual points. By the lower endpoint $p/u$, applying interpolation with factors exchanged gives the same conclusion for general $y$ and all $x$. Thus the rank drops at most at the product of two finite sets.

It follows that the sheaf map is injective and its rank-one cokernel torsion-free. Indeed the cokernel is locally free away from a finite set, and its free resolution of length one gives depth at least one at closed points. Its character by the table is $(1,0,-r)$, so it is $I_{Z'}\otimes M$ for a length-$r$ subscheme and a degree-zero line.

Finally these cokernels are general in the required family. The $2+2r$ dimensions of parameters are recovered up to finite choices. Apply the product transform at the mediant of the original interval. The target bundle of the injection is transformed in degree zero and its source in degree two by the same slope comparisons as before. Thus the cohomology sheaves of the transformed cokernel recover the two bundles by equivalence. Their stable exterior factors are recovered up to permutation, and restriction to the two axes recovers each elliptic isomorphism class. Different nonzero column scalars amount only to automorphisms. The construction is algebraic on an open subset by the universal families, trivializing the Hom lines there and taking the cokernel. Hence the image has dimension $2r+2$.

For completeness, a length-$r$ subscheme with $k$ distinct support points varies in dimension at most $r+k$. Indeed add a cyclic generator to the framed modules of (4) in [general-characteristics.md](general-characteristics.md), at a cost of $r$ parameters. A module with chosen generator has trivial automorphism group, so now the full frame dimension subtracts. Thus the nonreduced locus, even with a twist, has dimension less than $2r+2$. The distinct-point locus with twists is irreducible of dimension $2r+2$. This proves generality and gives (1) after absorption of the twist.
