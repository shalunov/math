# Sharp vanishing in degree 12 on eight generators

The two comparison tests below give the reduction for eight generators. The precise all-characteristic rank proofs for the earlier and central tests are in [Early comparison](early-eight.md) and [Integral comparisons](integral-small.md).

The [lower bound](boundary.md) is 12. In the common elliptic presentation the minimum is 13, and [central-obstruction.md](central-obstruction.md) shows that every first variation of the original degree-12 matrix at general common elliptic data has kernel dimension at least 408475 on its degree-zero cohomology. We use the [endpoint lattice modification](endpoint-lattice.md) before testing the middle. This leaves the **same** homogeneous relation space on the generic fiber,
$$
 R(t)=\left\langle (x_i(1+tT))\otimes y_i:1\le i\le17\right\rangle .
$$
Here $x_i,y_i$ are evaluation rows on $H=H^0(L)$ for general disjoint pairs on a smooth genus-one curve, $\deg L=8$. Work over an algebraic closure; in the rank tests use the integral certificates cited above.

## Two tests and how they fit together

The [endpoint recursion](endpoint-spectrum.md) gives the following raw slopes with multiplicities, in either order of the points.

| length | slopes |
|---:|---|
|2|$47/8$|
|3|$5\ (17),\ 31/6\ (5)$|
|4|$23/5\ (17),\ 146/31\ (5)$|
|5|$99/23\ (17),\ 641/146\ (5)$|
|6|$4\ (578),\ 53/13\ (85),\ 2646/641\ (5)$|

At length 3 split the ordinary bundle into its high and low summands, which is possible on a smooth elliptic curve. Their ordinary modifications at length 4 are respectively $U$ of slope $146/31$ and $V$ of slope $23/5$. This is also verified by the admissibility of 5 and $31/6$. They give exactly the compatible splitting of [endpoint-lattice.md](endpoint-lattice.md), using the sections of the high length-3 summand for the preceding subspace.

1. **Earlier test.** Use a general stable $\Theta$ of rank 13 and degree 61. Then $\operatorname{Hom}(\Theta,V)=\operatorname{Ext}^1(\Theta,U)=0$. At length 4 the twisted section and obstruction dimensions are
$$
 \begin{aligned}
    5(13\cdot146-61\cdot31)&=35,\\
    17(61\cdot5-13\cdot23)&=102.
 \end{aligned}
$$
We verify below that no nonzero twisted section lifts modulo $t^2$. By (3) of [endpoint-lattice.md](endpoint-lattice.md) the new length-4 special fiber has maximum slope at most $61/13$. Since $61/13<47/10$ and $47/10$ is admissible, the strict-input lemma of [elliptic.md](elliptic.md) with [general-characteristics.md](general-characteristics.md) gives at length 5 the bound
$$
                             8-\frac{17}{47/10}=\frac{206}{47}.
$$
For the reversed half the same earlier test applies on a nonempty open, since reversing the general lists and replacing $T$ by $-T$ preserves genericity. Only the first-order part of $(1+tT)^{-1}$ is used in this earlier test.

2. **Central test.** Both new pre-last maxima satisfy
$$
                            \frac{206}{47}<\frac{57}{13}.
$$
At length 6 the cohomological conditions at the central interval $(4,17/4)$ hold. They hold on the original summands by the displayed table, with [chain-monodromy.md](chain-monodromy.md) excluding the finite list of exceptional lines at equality 4. They then hold on the new extensions because the modifications are exact through these lengths, as in [endpoint-lattice.md](endpoint-lattice.md). Apply [comparison.md](comparison.md) with both test slopes $57/13$, which is admissible, with next value $235/57\in(4,17/4)$. Here $a=57$, $c=13$, $d=235$, $A=7$, $B=29$. The injective derivative certified below thus proves full rank for the actual central join over the fraction field.

The admissibilities used above follow either by the Farey walk of [general-slopes.py](general-slopes.py) or by inspecting the ancestors of the three indicated fractions. All open conditions can be imposed simultaneously. In fact projection from the auxiliary stable bundles gives dense opens on the common data including $T$, so the two earlier tests and the central test use just one perturbation.

## Smoothing the auxiliary bundles

Here it suffices that each of the three auxiliary bundles deforms to a general stable bundle on the smooth fiber. The unobstructed deformation of vector bundles over a smoothing is recalled in [comparison.md](comparison.md). Even without checking stability on the nodal curve, the stable locus is dense on smooth elliptic curves for these coprime numerical types. One elementary irreducibility argument for all bundles of fixed type on a fixed smooth curve is to twist high enough to generate and kill $H^1$. A general set of $k-1$ sections gives a subbundle $\mathcal O^{k-1}$ with line quotient, since a rank drop at a given point has codimension two. The extensions by this trivial bundle of lines of the resulting fixed positive degree form an irreducible family over the Picard variety, as the extension dimension is constant. Any two bundles can use a common large twist. This proves irreducibility, and stability is a nonempty open in the types here. The same argument with marked points and a relative twist applies over the smooth family. Thus smoothing the chosen inputs and imposing the open ranks is legitimate. In the earlier test $\Theta=L\otimes K^\vee$ varies over the requisite general stable bundles when $K$ does.

