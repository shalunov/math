# Characteristic-independent comparison ranks

## Common conventions

Work over an algebraically closed field, extending as needed. Use [integral-cyclic.md](integral-cyclic.md) for the marks, labels, line sections and paired functional. Use [integral-graphs.md](integral-graphs.md) for the two graph parameters, the residue test, the opposite-graph interpolation and the uniform collision. In the ordinary kernel calculation the direct sum over labels is needed only on the generic chart, where they are reduced. In the special tests, products of line-dependent factors are taken in the label algebra, and each tested row gives its coefficients there. Spanning all powers of a generator through degree $r-1$ therefore suffices in every characteristic.

Here is a useful detail about the rank reductions. On a graph the label algebra may be nonreduced. A free basis of high sections and a primary section on the closed fiber lift to free coordinates where the section dimension is constant. On the exact graph the high sections are explicit and can be retained in the lift, since the quotient by their span is free of rank one at the cyclic labels. For example this follows by lifting a basis modulo the radical of the finite algebra and using unit minors. Ordinary and varied factors are regular functions in these coordinates at disjoint projections. Changing the basis in a section space over the algebra is an invertible change of its coefficient coordinates over the field. Thus projections on the row spaces, leading coefficients of minors and the successive tests on the high and primary parts in the two separation notes are ordinary rank arguments on finite free spaces. They require neither individual idempotents nor inversion of the trace form at the limit. All graph lifts used below split off unit minors before division by the transverse parameter, allowing the indicated further parameters on the graph.

## Even numbers of generators

Take $n=2m$, $A\ge2$, $m\ge3A+3$. The small derivative for the two inputs of slope $m+1/(m-A)$ is injective for general smooth data. Use [graph-rows.md](graph-rows.md) and [graph-separation.md](graph-separation.md), with $K=m-3A$ and with the output at zero replaced by
$$
                   g_0(Y)=Y^{m-1}-h^mY^{m+1},\qquad h=1/l .
$$
Here $l$ is the common line gluing. The transverse formulas and opposite-graph interpolation with $T=m+1$ are justified by the common conventions above. Use only the uniform collision, after the graph limits. For the high sections, formulas (4)–(7) of the separation note use power reduction, telescoping and initial coefficients equal to units up to row scalings. In particular in the right high test the products have exponents $-md-e$ up to a common monomial, $0\le d<m,\ 0\le e\le m$. In the left high test they have exponents $md+e-mj$ with $0\le d,e<m$, $0\le j\le K$. Both cover $r$ consecutive exponents. The common factors from the high evaluation points and transverse polynomials are units for general parameters, since one avoids only finitely many values on the support. The evaluations at the distinct freely chosen high points are ordinary Vandermondes. This proves both high ranks.

There is a short uniform primary argument when $K\ge1$. In [tridiagonal-primary.md](tridiagonal-primary.md) use only (2)–(6) of its Fourier calculation and the case of perturbation coefficient zero. Those identities are finite coefficient identities over the integers after adjoining units. In particular they involve no nonunit division with the coefficient interpretation of the average. Set $W=(-v)^{-1}$, so $W^r=(-1)^r$. The left varied factor is zero and, after nonzero row scalings, the tested rows contain
$$
                W^{md}\left(-[e<m-1]W^{e+1}
                                 +[e\ge1]hW^{e-1}\right),
                                \qquad 0\le d,e<m .                \tag{1}
$$
They contain also these rows multiplied by $W$: use the next left block in (3) of [graph-separation.md](graph-separation.md), since $t^{-m}$ is a nonzero scalar times $W$. This same single-block shift works for both parities. At each fixed $d$, the rows at $e=0$ and their shifts give positions $1,2$ relative to $md$. The row $e=1$ gives position zero by subtraction and division by $h$. From positions $0,1$ the recurrence supplies every position up to $m-1$. Shifting the resulting span by one gives position $m$ as well. This covers $0$ through $m^2$. No separation of opposite signs is needed in characteristic two.

This proves the small comparison in the stated range. 

## Odd numbers of generators

Use $|p-q|=1$, $p,q\ge100$, and all the numerical hypotheses of [unequal-separation.md](unequal-separation.md), strengthening its first inequality to
$$
                       (p+q+T+1)A\le r-2q-1,\qquad
                             T=\lfloor q/2\rfloor+20 .             \tag{2}
$$
Then the small comparison of [unequal-primary.md](unequal-primary.md) holds in every characteristic. We check the characteristic-dependent points of that proof and its prerequisites.

First, for the transverse lifts in the two orders, [integral-graphs.md](integral-graphs.md) covers $p=q+1$ and the first-order upper bound for $p=q-1$. In the latter case the calculation (3)–(5) of [unequal-lift.md](unequal-lift.md) works whenever two is a unit. The surviving coefficients are $2b_\ell$ or $2\mu(-1)^p b_\ell$, and the pivots use powers of independent parameters. In characteristic two use [binary-lift.md](binary-lift.md) instead. Rescaling to the polynomial $1+y^r$ requires only existence of a constant root over the algebraic closure. The unrestricted higher terms and opposite-graph rank at general markings are supplied by the formal coordinates and (2).

For the projected and unprojected high tests use [unequal-separation.md](unequal-separation.md). Matrices of distinct monomials at freely chosen general evaluation points have full possible rank in every characteristic by independence as functions. In the first group of the right high test the boundary coefficients after the indicated power divisions and the moment subtraction are units up to monomial factors. The interpolation in the $b_h$ uses distinct nonzero values and ordinary powers. Thus (3) of [odd-moments.md](odd-moments.md) is available on **each coefficient** of the high polynomial $P$.

For the second group of that test, choose the $H'$ nonzero points $z_h$ freely and distinctly, with $\zeta_h=z_h^q$ allowed to depend on $h$. This removes a possible inseparability issue. At each single $h$ take the linear functional on the label algebra obtained from an annihilating vector by combining its high-polynomial coordinates with coefficients $z_h^i$, $1\le i\le H'$. The first group already forces all baseline moments (3) of the moments note to vanish for this functional. The second group at this point gives exactly its equations (4) with $\zeta=\zeta_h$. The support-translation proof there forces all its moments to vanish, since $\zeta_h\ne0$. Apply this separately at each $h$. The Vandermonde in the $z_h$ then kills the original coefficient functionals. The second group therefore has the required complementary rank without any condition on the number of distinct $q$-th roots of one element.

The left high test uses the unrestricted part of Lemma 2 of [odd-moments.md](odd-moments.md). Its row differences cross at an index where one coefficient becomes zero and the preceding coefficient is a unit. All other coefficients agree after normalization, including in characteristic two. Thus the isolated monomials and consecutive shifts still span both channels. The exact cancellation of primary columns by translated block rows uses a difference of equal values and holds in characteristic two as well. All projections and their corrections use only the unrestricted monomial evaluation ranks just described.

Finally, (1)–(10) of [unequal-primary.md](unequal-primary.md) are valid with coefficient extraction at the marks. The interior Fourier coefficients are signs by the telescoping identity. The geometric series have monomial unit leading coefficients. In (2) of that note the orders of $1$ and $\Phi_L$ differ, as do the orders of $1$ and $\Phi_R$. The subtractions in the extraction of (8)–(10) cancel the indicated geometric progressions identically, and the surviving terms have strictly earlier order than the remaining errors or other summands. Thus these leading coefficients are units also in characteristic two. The last coverage check gives a full power basis in the label algebra. This completes the odd comparison.

