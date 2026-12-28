# Paired evaluations on an elliptic curve

This is a sufficient interpolation theorem for the construction in [elliptic.md](elliptic.md). Everything in this file is over $\mathbb C$. The auxiliary integer $r\ge2$ need not be a quadratic threshold.

Choose an elliptic curve $E$ without complex multiplication, and a basis $P,Q$ of the free $(\mathbb Z/r)$-module $E[r]$. Set
$$
 X=E\times E,\qquad Z=\{(iP,iQ):i\in\mathbb Z/r\}\subset X.
$$
Call a rational number $1<\mu<r$ **admissible** if there are no positive integers $p,q,u,v$ with
$$
 uq-pv=1,\qquad r\mid pu,\qquad \frac pq<\mu<\frac uv. \tag{1}
$$
Equality with one endpoint does not exclude membership in another open interval, so all the inequalities in (1) matter.

**Interpolation theorem.** Write $\mu=a/b$ and $\nu=r/\mu=c/d$ in lowest terms. For admissible $\mu$ the map
$$
 H^0(E,F)\otimes H^0(E,B)\longrightarrow
 \bigoplus_{i\bmod r}F_{iP}\otimes B_{iQ} \tag{2}
$$
is an isomorphism for general stable bundles $F,B$ of slopes $\mu,\nu$ and ranks $b,d$ respectively. Here subscripts denote fibers. Set
$$
 g=\gcd(a,r),\qquad e=r/g,\qquad d=a/g,\qquad c=eb.
$$
If $\gcd(e,g)=1$, (2) is an isomorphism for *all* $F,B$ avoiding fixed finite subsets of their respective moduli curves. The finite exceptional set for each bundle is independent of the other bundle.

## Elliptic-curve facts and conventions

We use the classical classification of bundles on an elliptic curve and the elliptic Fourier–Mukai equivalence. See [Bridgeland, §3, in particular Theorem 3.2, Proposition 3.3 and Remark 3.4](https://arxiv.org/pdf/alg-geom/9705002#page=5), and for the determinant formulation see [Bodnarchuk–Drozd–Greuel, Theorem 1.1](https://publications.mfo.de/bitstream/handle/mfo/1154/OWP2009_20.pdf#page=4). A stable bundle has coprime degree and rank and is determined by these and its determinant. The moduli curve of stable bundles of the indicated coprime invariants is the corresponding Picard curve, identified with $E$ after an origin is chosen. There is a universal family, unique up to tensoring by a line bundle from the parameter curve. Its integral transform from the original curve to the parameter curve is an equivalence. In rank and degree coordinates the matrix for the first family is
$$
       M_1=\begin{pmatrix}a&b\\ \ell&k\end{pmatrix},\quad ak-b\ell=1.
$$
Indeed the first row follows from Riemann–Roch and the determinant from preservation of the Euler pairing. For the second family use $M_2$ with first row $(c,d)$. In either case the transform of the structure sheaf is a vector bundle in degree zero, by positive slope and base change. The transform of a skyscraper is a vector bundle as well. All these images are stable by simplicity. The exterior product of the two kernels gives an equivalence $\Phi:D^b(X)\to D^b(Y)$, $Y=E\times E$ the two parameter curves. An inverse is given by the exterior product of the inverse kernels, by the composition formula.

On either product the Néron–Severi group is identified with integral symmetric matrices using the product principal polarization. The diagonal entries give degrees on the coordinate curves. The off-diagonal entry is the coefficient of the normalized Poincaré class, with sign fixed by convention. This description follows by subtracting the two coordinate line bundles and using $\operatorname{Hom}(E,\widehat E)=\mathbb Z$. The self-intersection of a class $H$ is $2\det H$, by the squares and mutual intersections of the coordinate and Poincaré classes. Pullback by $(s,t):E\to E^2$ gives degree $(s,t)H(s,t)^T$. A line bundle of class $H$ invariant under translation by $(P,Q)$ therefore has $r\mid H_{ij}$ for every entry. In fact its translation homomorphism is given up to overall sign by the matrix $H$, and $P,Q$ are a basis.

On numerical Chern characters $\Phi$ acts by $M_1\otimes M_2$ on the four entries from exterior products, listed in the order rank, first degree, second degree, top character. The mixed Néron–Severi coefficient is carried to itself up to sign. To see the latter statement, the mixed cohomological summand $H^1(E)\otimes H^1(E)$ maps to itself by the product formula and parity on each elliptic curve. Its algebraic part is a single line and the Euler pairing on that line is nonzero. The equivalence preserves this pairing.

## The complex and its symmetry

The transform $C=\Phi(I_Z)$ is the two-term evaluation complex
$$
                       V\longrightarrow W
$$
in degrees $0,1$, with $V=\Phi(\mathcal O_X)$, $W=\Phi(\mathcal O_Z)$. Fiberwise it is (2). Both bundles have rank $N=ac=rbd$. The first is an exterior product and the second is a direct sum of $r$ exterior products. There is no mixed class in either first Chern class, and
$$
             c_1(W)-c_1(V)=\operatorname{diag}(e,g).             \tag{3}
$$
For instance the difference of the first slopes is $k/b-\ell/a=1/(ab)$, and $N/(ab)=e$. Write $\sigma_1,\sigma_2$ for the two slopes of $V$. Each bundle restricts semistably to a general translate of any elliptic curve $(s,t)E$. This follows from preservation of semistability under isogenies and tensor products in characteristic zero. Here it can also be seen just with line bundles. A stable bundle of rank $b$ and degree $a$ is the pushforward of a line bundle of degree $a$ along a cyclic étale isogeny of degree $b$. Such a pushforward splits into equal-degree lines after pullback, hence is semistable and therefore stable by coprimality. Twisting the pushforward by arbitrary degree-zero lines covers every determinant. A common further isogeny thus gives the asserted semistability for sums of exterior products with the same slopes, including constant pullbacks.

Translations by $Z$ on $X$ conjugate under $\Phi$ to translations followed by tensoring with degree-zero lines on $Y$. Indeed, shifting the input of the universal family by a point changes its determinant parameter by translation by plus or minus the degree times that point. The remaining line bundle comes from the parameter curve by universality and has degree zero by restriction to a slice. In particular the conjugated functors are exact on sheaves. They carry the group composition isomorphisms transported by the equivalence, which suffice for taking equivariant kernels, cokernels and invariant Ext groups. The object $C$ has the transported linearization of $I_Z$.

We give details of the dimension argument so the group action and the role of a surface in the proof are explicit. Write $\operatorname{ext}^i_Z$ for the dimension of the invariant part of an Ext group between linearized objects. The following facts apply.

* $\operatorname{ext}^1_Z(C,C)=4$. Under the equivalence this is the self-Ext dimension of $I_0$ downstairs on the abelian surface $X/Z$, since $I_Z$ is the pullback of $I_0$ by the étale quotient. Indeed equivariant sheaves descend and taking invariants is exact. Riemann–Roch gives self-Euler characteristic $-2$ there, and the endomorphisms are scalars, as seen by taking the double dual. Serre duality gives the claim.
* For any linearized sheaf $T$ on $Y$ of positive rank, $\operatorname{ext}^1_Z(T,T)\ge2$. The scalar map $H^1(\mathcal O_Y)\to\operatorname{Ext}^1(T,T)$ is injective by trace, since its composite with trace is multiplication by rank. Its image is invariant, as tensor twists cancel and translations act trivially on $H^1(\mathcal O_Y)$. Serre duality is compatible with these actions, since they preserve trace and the translation-invariant two-form.
* If $T$ is linearized, the cohomology sheaves of $\Phi^{-1}T$ have ordinary translation linearizations on $X$, so each descends through $X\to X/Z$. In particular $\operatorname{ch}_2(\Phi^{-1}T)$, viewed as an integer, is divisible by $r$, and so are all entries of its first Chern matrix by determinant invariance. The alternating sum $\chi_Z(T,T)$ of invariant Ext dimensions is $\chi(T,T)/r$. Indeed one can take the alternating sums for all pairs of inverse-image cohomology sheaves by the truncation triangles and exactness of invariants. For each such pair the invariant Euler pairing downstairs scales by $r$ on pullback by étale Riemann–Roch. This argument requires descent only of sheaves.

Suppose for a contradiction that (2) fails generically. Then $K=\ker(V\to W)$ and $J=\operatorname{coker}(V\to W)$ both have the same positive rank $t$. They are linearized. The hyper-Ext spectral sequence
$$
 E_2^{p,q}=\bigoplus_i\operatorname{Ext}^p(H^i C,H^{i+q} C)
             \ \Rightarrow\ \operatorname{Ext}^{p+q}(C,C)
$$
is functorial for the exact symmetries above. The column $p=1$ survives, since $0\le p\le2$ on a smooth surface. By exactness of invariants we get
$$
 4\ge\operatorname{ext}^1_Z(K,K)+\operatorname{ext}^1_Z(J,J)\ge4. \tag{4}
$$

## Isotropy of the kernel

We claim that the torsion-free $K$ is slope semistable for the product polarization. Otherwise take the first term $S$ in its Harder–Narasimhan filtration and $T=K/S$, both positive-rank linearized sheaves since translations and degree-zero twists preserve the filtration. We have $\operatorname{Hom}(S,T)=0$. The elementary Mukai inequality gives
$$
 \operatorname{ext}^1_Z(K,K)\ge\operatorname{ext}^1_Z(S,S)+
 \operatorname{ext}^1_Z(T,T).
$$
Indeed endomorphisms of $K$ preserve $S$. The kernel of the map to endomorphisms of $S$ and $T$ is $\operatorname{Hom}(T,S)$ and the obstruction to lifting a pair is its action on the extension class in $\operatorname{Ext}^1(T,S)$. Take invariant dimensions, use $\operatorname{Ext}^2(T,S)=0$, and subtract the additive Euler pairing from twice the endomorphism dimension using invariant Serre duality. This proves the inequality and contradicts (4).

For a semistable sheaf on this abelian surface $\chi(K,K)\le0$. To see it directly, each stable factor $U$ has $\chi(U,U)\le0$ by simplicity, trace and Serre duality. Writing $s_U=c_1(U)/\operatorname{rk}U$, $z_U=\operatorname{ch}_2(U)/\operatorname{rk}U$, this gives $2z_U\le s_U^2$. Average with weights proportional to ranks. The differences $s_U-s_K$ are perpendicular to the polarization, so the Hodge index inequality gives $2z_K\le s_K^2$, as required. On the other hand
$$
 \chi(K,K)/r=\chi_Z(K,K)=2\operatorname{ext}^0_Z(K,K)-2\ge0
$$
by (4). Thus $\chi(K,K)=0$.

## The numerical obstruction

Write
$$
 \operatorname{ch}(\Phi^{-1}K)=(h,-rH,rm),\qquad
 H=\begin{pmatrix}x&z\\z&y\end{pmatrix},
$$
with integral entries by the descent argument above. Riemann–Roch and isotropy give $r(xy-z^2)=hm$. Put $A=\nu x$ and $B=\mu y$. The product transform yields
$$
 \frac tN=h+m-A-B>0,\quad
 t\sigma_1-c_{1,1}(K)=e(A-m),\qquad
 t\sigma_2-c_{1,2}(K)=g(B-m).                                   \tag{5}
$$
For instance the first slope difference in (5) is $(rcx-rdm)/a$. The mixed entry of $c_1(K)$ is $\pm rz$.

The inclusion $K\subset V$ implies that $t\operatorname{diag}(\sigma_1,\sigma_2)-c_1(K)$ is positive semidefinite. Indeed on a general translate of each primitive elliptic direction the inclusion restricts to a sheaf injection and the ambient bundle is semistable. Testing on all integer directions suffices. Thus $A,B\ge m$. Also $J$ is a quotient of $W$, and $c_1(J)=c_1(K)+\operatorname{diag}(e,g)$. Testing the two coordinate directions gives $1-A+m\ge t/N$ and $1-B+m\ge t/N$, or $A,B\ge h-1$. Torsion in a quotient can only increase its degree on a general curve.

As $A+B<h+m$, we have $m<h$ and $m>h-2$, whence $m=h-1$. Both $A,B$ belong to $[h-1,h)$ with $A+B<2h-1$. The product of the diagonal entries of the positive semidefinite matrix above is less than $eg=r$, while its off-diagonal entry is $\pm rz$. Consequently $z=0$ and
$$
                         AB=h(h-1).                             \tag{6}
$$
If $h=0$, both factors are negative, impossible. If $h=-w<0$, then $-A,-B>w$ and $-A-B>2w+1$, giving $AB>w(w+1)$, again impossible. If $h=1$, the integrality of $x,y$ and $\mu,\nu>1$ give $A=B=0$, so $t=N$. But (2) has positive rank, since both bundles are generated at each point by the slope inequality and Serre duality.

Thus $h\ge2$ and $x,y>0$. Equation (6) and $A<h$ imply $h-1<B<h$. Therefore
$$
               \frac{h-1}{y}<\mu<\frac h y,\qquad rxy=h(h-1).
$$
Split $y=qv$ with $q=\gcd(y,h)$ and $v\mid h-1$, possible by coprimality of $h,h-1$. Then $u=h/q,\ p=(h-1)/v$ satisfy $uq-pv=1$, $pu=rx$, and the displayed interval is exactly $(p/q,u/v)$. This contradicts admissibility and proves generic invertibility.

## Separating the two exceptional sets

The determinant of (2) now defines an effective divisor on $Y$ of bidegree $(e,g)$ without mixed part by (3). It is invariant under translation by $(\pm aP,\pm cQ)$, by the symmetry of $Z$. The two coordinate translations have orders $e$ and $g$ since $\gcd(b,g)=1$. If $\gcd(e,g)=1$, the generated cyclic group contains both coordinate translations separately. The divisor descends to the product of the two quotient curves. Downstairs it has bidegree $(1,1)$ with zero mixed class, so its line bundle is an exterior product of two degree-one lines. Indeed the mixed homomorphism vanishes after pullback by isogenies, hence vanishes, and degree-zero lines on a product split. The unique section up to scale is a product. Pulling its zero divisor back proves the stated assertion about fixed finite exceptional sets.
