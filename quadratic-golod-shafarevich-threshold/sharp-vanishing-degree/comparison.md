# Testing a central deformation on smaller endpoint bundles

This note is for the unrestricted vanishing problem. It proves a sufficient criterion replacing the two very large spaces in [middle-deformation.md](middle-deformation.md) by independently variable small bundles. See [fourteen.md](fourteen.md) for an application beyond the common elliptic minimum.

Let $E$ be a smooth genus-one curve over an algebraically closed field, $L$ of degree $n$, $H=H^0(L)$, and $(z_i,w_i)$ a list of $r$ pairs with all $2r$ points distinct. Use fiber coordinates and denote evaluations on $H$ by $x_i,y_i$. Any scaling of either evaluation scales the corresponding relation. Use common data for every bond.

## The comparison

For a vector bundle $C$ define
$$
 P(C)=\ker\left(H^0(C)\otimes H\longrightarrow
        \bigoplus_i C_{z_i}\otimes L_{w_i}\right),
$$
using evaluation on the two factors. For another bundle $D'$ define $Q(D')$ by reversing the pairs and the tensor factors. A functional $u$ on $H$ gives contractions $p_u:P(C)\to H^0(C)$ and $q_u:Q(D')\to H^0(D')$. Form the two maps
$$
\begin{aligned}
 M &= \bigoplus_i p_{x_i}\otimes q_{y_i},\\
 N &= \bigoplus_i(p_{x_iT}\otimes q_{y_i}-p_{x_i}\otimes q_{y_iT}),
\end{aligned}                                                     \tag{1}
$$
from $P(C)\otimes Q(D')$ to $\bigoplus_i H^0(C)\otimes H^0(D')$ for a **single** $T\in\operatorname{End}(H)$. Write $\delta(C,D')$ for the induced map from $\ker M$ to $\operatorname{coker}M$.

**Lemma.** Suppose $\delta(C,D')$ is injective for a dense open set of pairs of stable bundles of prescribed slopes $x,x'$ with common fixed $E,L,z_i,w_i,T$. Then $\delta(C_0,D'_0)$ is injective whenever
$$
                 \mu_{\max} C_0<x,\qquad \mu_{\max} D'_0<x'.
$$

Indeed both maps in (1) are natural under arbitrary bundle maps. A sheaf injection induces injections on the section spaces and hence on $P,Q$ and $\ker M$. Nothing is required of the induced cokernel maps. Every bundle of maximum slope strictly below $x$ embeds as a sheaf into a finite sum of stable bundles of slope $x$ from any prescribed nonempty open of their moduli curve. For completeness, take the common kernel $B$ of maps from the bundle $C_0$ to these stable targets. Finitely many suffice, since each strict decrease drops rank. The quotient embeds in a finite sum and has maximum slope at most $x$. Thus for a general stable target $C$ of this slope, $\operatorname{Ext}^1(C_0/B,C)=0$ by duality, excluding the finitely many stable factors at equality. If $B$ were nonzero, Riemann–Roch would give a nonzero map $B\to C$, and it would lift to $C_0$, a contradiction. This is the strict-input argument in [elliptic.md](elliptic.md).

First choose the summands for $C_0$ among those with dense open good fibers on the right. Choose the summands for $D'_0$ in the intersection of the corresponding finitely many good opens. The two sums give a direct sum of injective maps $\delta$ by additivity in each variable. Naturality and the injection on the kernels imply the lemma.

In particular use the actual endpoint bundles $C_0=F_{j-1}$ and $D'_0=G_{j-1}$ from the ordinary forward and reversed recursions. Their sections already impose all internal bonds of their respective length-$j-1$ blocks. At each $z_i$ the first bundle has ordinary endpoint evaluation since its modifications are at the $w_i$, and vice versa for the other one. Hence (1) gives precisely the map of [middle-deformation.md](middle-deformation.md) in length $2j$. If the four spaces and the ordinary joining map there satisfy its constant-rank hypotheses, the lemma proves vanishing in degree $2j$ for the explicit family
$$
       R(t)=\left\langle (x_i(1+tT))\otimes y_i:1\le i\le r\right\rangle
             \subset H^*\otimes H^*                                  \tag{2}
$$
over the function field, and for general choices of the data. The actual relation tensor is the same at every bond. In particular the two terms of $N$ have opposite signs even when the comparison bundles are unrelated.

## Specializing a small test

Here is a convenient sufficient procedure for $n=2m$, $r=m^2+1$. Take $x=x'=a/c>1$ in lowest terms, admissible for general pairs in the sense of [general-pairs.md](general-pairs.md), with
$$
                  m< (na-rc)/a < r/m.
$$
Write $d=na-rc$, $A=d-ma$, $B=ra-md$. For general smooth data, general stable $C,D'$ of rank $c$, degree $a$, give one-step endpoint bundles $F,G$ of rank $a$ and degree $d$. Explicitly,
$$
 F=\ker\left(H^0(C)\otimes L\longrightarrow
               \bigoplus_i C_{z_i}\otimes L|_{w_i}\right)
$$
where the target is a sum of skyscraper sheaves. The definition of $G$ reverses the lists. By admissible interpolation they are semistable, in any characteristic by [general-characteristics.md](general-characteristics.md). In particular they have $d$ sections apiece and $P(C)=H^0(F)$, $Q(D')=H^0(G)$. The interval resolution for $(m,r/m)$ and the strict bounds on their slopes give
$$
               \dim\ker M=rA^2,\quad
               \dim\operatorname{coker} M=B^2.                        \tag{3}
$$
This is (3) in [middle-deformation.md](middle-deformation.md).

It suffices to test a specialization, even on an integral nodal cubic, with the following properties.

* $C,D'$ are stable vector bundles of the indicated numerical types. All marked points are distinct and smooth, the individual evaluations of the two bundles are surjective at the required points, and $h^0(C)=h^0(D')=a$, $h^0(L)=n$, $h^0(F)=h^0(G)=d$.
* The kernel of $M$ has dimension $rA^2$ and the induced $\delta$ is injective for some $T$.

Indeed $H^1$ vanishes for each of the five bundles by Riemann–Roch. Thus in families the maps are between locally free spaces of the indicated constant dimensions near the test. In any bases,
$$
 \operatorname{rank}\begin{pmatrix}M&0\\N&M\end{pmatrix}
       =2\operatorname{rank} M+\operatorname{rank}\delta .
$$
Consequently rank at least $2d^2-rA^2$ of the displayed matrix is open. On returning to general smooth data, (3) proves injectivity. The common parameters, including $T$, can be chosen first since a dense open on the total family contains a dense open of the pair of moduli curves over the generic common data. All statements may be checked after extending algebraically closed fields.

Here are the deformation and irreducibility details behind this use of openness. A nodal plane cubic smooths by deforming its equation. Moving distinct smooth markings is smooth over that base. Vector bundles on the curve lift over every infinitesimal extension of this deformation, since the obstruction group $\operatorname{Ext}^2(C,C)$, and likewise for each other bundle, vanishes on a curve. Equivalently the locally finitely presented stack of bundles over the curve family is smooth there by the infinitesimal criterion. One can use a scheme chart by twisting high enough to have generation and vanishing of $H^1$, and choosing a basis of sections. Stability is open for the resulting flat families on integral projective curves. Thus the test lies in the closure of smooth data with stable bundles. On smooth genus-one curves the stable bundles of fixed coprime numerical type are parametrized by their determinants, giving irreducible moduli curves. The smooth plane cubics form an open of a projective space, the marked points and line parameters have irreducible fibers, and the bundle parameters likewise. The choices of section coordinates and $T$ preserve irreducibility. This proves the required generic statement. No elliptic interpolation statement at a singular fiber is assumed.
