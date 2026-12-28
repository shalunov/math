# Leaving a single letter free in the middle

Here is a refinement of Step 3 of [outer-blocks.md](outer-blocks.md). It works over algebraically closed fields of any characteristic with the generic elliptic data used there. Keep $E,Z$ general and take $L$ of degree $n$ with parameter generic over the algebraically closed field $k$ of the curve and the marked pairs alone. Other data may be taken over a further algebraically closed extension. In particular the two endpoint bundles may depend on $L$ and on the change of lattices.

## The one-letter lemma

Let $F,G$ be endpoint bundles for opposing blocks, with available solutions their sections, and with the contractions at the two inward ends given by ordinary evaluation at the respective marks. It suffices that the fibers there embed into the preceding solution spaces compatibly with evaluation. Suppose $x,y$ are admissible slopes in $(1,r)$ for [general-characteristics.md](general-characteristics.md), with
$$
            \mu_{\max} F<x,\qquad \mu_{\max} G<y,\qquad
                               r/x+r/y\ge n .                     \tag{1}
$$
Then the two blocks joined through one free letter have zero solution space.

Indeed embed $F,G$ separately in sums of general stable bundles $C,D$ of slopes $x,y$ **defined over $k$**. This follows from the strict-input argument of [comparison.md](comparison.md). For clarity, the common kernel of maps to such bundles over the extension still stabilizes after finitely many target choices. The quotient has maximum slope at most the test slope. A general target chosen over $k$ avoids the finitely many factors of that quotient at equality, since the $k$-points are infinite on the moduli curve even after the larger base change. Thus the Ext vanishing used in the argument still holds. One can require the semistability of both ordinary modifications for $C,D$ by admissibility, on nonempty opens over $k$.

The maps on sections are injective, and all contractions at the two bonds commute with the bundle maps and their fiber maps. Hence it suffices to solve the constraints for $C,D$. Write $G_Z(C)$ for the untwisted modification of [interval-resolution.md](interval-resolution.md) and $G_{Z^{\rm op}}(D)$ for the reversed one. The kernel of the two bonds is
$$
       H^0\left(E,L\otimes G_Z(C)\otimes G_{Z^{\rm op}}(D)\right).
$$
In fact a word is a section on the middle site with coefficients in $H^0(C)\otimes H^0(D)$. At a mark in the second list it must take values in the appropriate evaluation kernel on the left, and at a mark in the first list in the corresponding kernel on the right. The two lists are disjoint, so imposing both amounts exactly to tensoring the two modifications.

Equivalently the sections are morphisms
$$
              G_Z(C)^\vee\longrightarrow L\otimes G_{Z^{\rm op}}(D).
$$
The two bundles are semistable of respective slopes $r/x$ and $n-r/y$. If the former is larger this Hom is zero. At equality, a nonzero map requires an isomorphic stable factor. Before the twist by $L$ all factors are defined over $k$. Equality of determinants for a pair of factors of common rank $d$ prescribes $L^d$ over $k$, impossible for the generic $L$ since multiplication by $d$ has finite fibers even in positive characteristic. This argument works for any finite selection of the test bundles over $k$ and proves (1).

## Symmetric middle path

When $k_{\rm mid}=D-2h=2b+1$ in the outer construction and $b\ge1$, replace its strict final path condition by existence of admissible slopes $z_0,\ldots,z_{b-1}$ in $(1,r)$ satisfying
$$
     \sigma<z_0,\qquad f(z_i)< z_{i+1}\quad (i<b-1),\qquad
                         f(z_{b-1})<2r/n .                       \tag{2}
$$
For $b=0$ require $\sigma<2r/n$. In this version keep $n<r$. The slope $n/2$ is admissible because its reduced numerator is below $r$. Hence $2r/n$ is also admissible by exchanging the two factors in interpolation.

Propagate the two modified outer endpoints inward by $b$ ordinary steps each, using the strict-input bound as in the outer proof. The fibers at the new inward ends still embed into the preceding section spaces because the evaluations are away from the modification points. Both maximum slopes are strictly less than $2r/n$ by (2), so the lemma with $x=y=2r/n$ kills the remaining solutions. As in the outer proof this establishes the full rank on the changed lattices after reduction and thus over the original generic field. No new perturbation is made at the free letter.

The point of the refinement is that the last slope can be **equal** to $n/2$ on both sides after one further modification, even if a strict path continued through that rational value would have to round across another interval. The strict comparisons before the free site are still required by this proof.
