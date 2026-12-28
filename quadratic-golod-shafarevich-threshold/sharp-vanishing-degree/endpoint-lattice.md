# Changing the endpoint lattice before applying the central test

Here is a way to use an earlier first variation even when the first variation of the entire degree cannot be injective. The construction works over a smooth elliptic curve $E$ in arbitrary characteristic. Write $\mathcal O=k[[t]]$, $K=k((t))$, and use constant curve, points and line bundle $L$ over this ring. A lattice means a finite free $\mathcal O$-module spanning the given $K$-space. We use the **same** relations $(x_i S)\otimes y_i$ at every bond, $S=1+tT$ on $H=H^0(L)$, with disjoint marked lists as in [comparison.md](comparison.md).

## Compatible replacement

Recall the forward bundle construction near the identity from [middle-deformation.md](middle-deformation.md). Write $\mathcal F_h$ for the endpoint bundle in length $h$, and $\mathcal W$ for the preceding section space in length $h-1$. Assume all the needed individual surjections and $H^1$ vanishings through length $h$ on the special fiber. The bundle has a map
$$
                         \mathcal F_h\to\mathcal W\otimes L
$$
which is an isomorphism off the $y_i$. Indeed the conditions forming it are the elementary modifications there by the preceding contractions $p_{x_iS}$. All sections and maps here can be taken over $\mathcal O$, by cohomology and base change. On the special fiber write $F_h=\mathcal F_h|_0$ and $W=\mathcal W/t\mathcal W$.

Suppose $F_h=U\oplus V$ and there is a subspace $B\subset W$ such that $U$ maps to $B\otimes L$ and its map there is an isomorphism off the $y_i$. For instance if the preceding endpoint splits and $U$ is the ordinary modification of one summand, take $B$ to be that summand's section space. Replace
$$
 \widetilde{\mathcal W}=\ker(\mathcal W\to W/B),\qquad
 \widetilde{\mathcal F}_h=\ker(\mathcal F_h\longrightarrow F_h\to V).
                                                                    \tag{1}
$$
Targets on the special fiber are understood as pushed forward. Both kernels are locally free, as is seen by lifting local frames adapted to the subspaces. The new bundle maps to $\widetilde{\mathcal W}\otimes L$ by the first condition on $U$. This is still an isomorphism off the $y_i$, since on that open the two kernels are taken along corresponding subspaces. There is an exact sequence on the special fiber
$$
             0\longrightarrow V\longrightarrow \widetilde F_h
                        \longrightarrow U\longrightarrow0 .       \tag{2}
$$
The inclusion is given by multiplying lifts of sections of $V$ by $t$. This is the elementary modification along the special fiber.

The generic spaces are unchanged. In particular contraction by $x_i S$ on the last coordinate now takes sections into the **new** preceding lattice. Modulo $t$ the contraction is ordinary evaluation of (2), because the entire inclusion factors through the new lattice and is an isomorphism near the $x_i$. No pole from an off-diagonal block of $T$ is introduced. This last point requires compatibility with $B$ in (1).

Use the new lattice and continue to form the endpoint bundles beyond length $h$ by the usual modifications. Over $K$ this still computes the original dual word spaces. On the special fiber it propagates (2) by the ordinary recursion. As long as the two original summands have the needed individual surjections and $H^1=0$ throughout this continuation, the same is true of the extensions. Indeed sections and the elementary modifications are exact on these extensions by the kernel diagram. This also shows that the two cohomological vanishings at the central resolution persist if they hold for the two constituent branches. The conclusions apply independently on the reversed side with $y_i S^{-1}$ in place of the varied contraction.

## A first-order test for the new maximum slope

Let $\Theta$ be a fixed bundle such that
$$
       \operatorname{Hom}(\Theta,V)=0,\qquad
       \operatorname{Ext}^1(\Theta,U)=0 .
$$
Assume no nonzero section of $F_h\otimes\Theta^\vee$ lifts to a section of $\mathcal F_h\otimes\Theta^\vee$ modulo $t^2$. Then
$$
                        \mu_{\max}\widetilde F_h\le\mu(\Theta).    \tag{3}
$$
Indeed a section of $F_h\otimes\Theta^\vee$ comes from $U$. Its first obstruction to lifting lies in $\operatorname{Ext}^1(\Theta,F_h)$. Projection to $\operatorname{Ext}^1(\Theta,V)$ is an isomorphism and gives the connecting map for (2). One can see this by choosing local lifts to $\mathcal F_h$ modulo $t^2$ and dividing the differences by $t$. Taking their $V$-components gives exactly the differences of the local lifts in (2) under its displayed inclusion. Thus the connecting map is injective and $\operatorname{Hom}(\Theta,\widetilde F_h)=0$. If the top slope of $\widetilde F_h$ exceeded $\mu(\Theta)$, Riemann–Roch would give a nonzero map from $\Theta$ to the top subbundle, proving (3) by contradiction.

In a matrix calculation of the section condition with locally free source and target, the no-lifting test is simply injectivity of the derivative from kernel to cokernel. More generally a presentation of sections inside a larger fixed space by linear constraints can be used directly if it computes sections also modulo $t^2$. This is automatic for the iterated kernel construction while the required preceding sections commute with base change.

## Applying the central comparison

After such changes one has lattices for the two halves and the two spaces one site shorter. At the middle, use the actual joining matrix with $x_i S$ on the left and $y_i S^{-1}$ on the right. Its ordinary version with $x_i,y_i$ instead is the paired evaluation of the new endpoint bundles, since each of the maps used there is an isomorphism at the evaluation points. The ordinary version has constant rank whenever the central vanishings of [middle-deformation.md](middle-deformation.md) hold at the special fiber. Everything in its minor argument is then valid over $\mathcal O$, using the difference of the two joining maps divided by $t$. When (1) is used at or before length $j-1$ of a half of length $j$, the final ordinary step on the special fiber has precisely the form $P(C)$ or $Q(D')$ of [comparison.md](comparison.md) with the new pre-last bundles. Thus a successful small comparison using (3) proves generic full rank for the original homogeneous relations.

A successful derivative **after** changing the lattices need not be an injective first derivative in the original word coordinates. The generic minor may have higher order in the original bases, since (1) is a change of basis only after inverting $t$.
