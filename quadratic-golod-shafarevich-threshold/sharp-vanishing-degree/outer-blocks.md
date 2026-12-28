# Modifying two outer blocks before solving the middle

Let $n=2q+1$, $p=q+1$, $r=pq+1$, $f(z)=n-r/z$ and $D$ the [universal lower bound](boundary.md). Write the target degree as $e=3j+u$, with $u=0$ or $1$, and put
$$
                         h=j+2,\qquad k=e-2h\ge0 .
$$
The construction is an application of [endpoint-lattice.md](endpoint-lattice.md) on two disjoint outer blocks. It works also for remainder zero, where [two-joins.md](two-joins.md) proves that every first variation of the entire degree has a nontrivial kernel in the ordinary first-passage case.

## Criterion

Use general common elliptic data in an algebraically closed field. Assume the following on both sides in the original [endpoint recursion](endpoint-spectrum.md).

* Through length $h$ all raw slopes are greater than one. At length $j$ they lie in $[p,r/q]$ and their constituents avoid the fixed finite exceptional classes at equality in the interval resolution. Write $x_0$ for the maximum at length $j-1$.
* At length $j+1$ the slopes are $p$ and $f(p)$. Their respective ordinary images at length $j+2$ are semistable of slopes $f(p)$ and $f(f(p))$.

Suppose there are admissible reduced fractions $x=a/c$, $y=a'/c'$ in $(1,r)$ with
$$
       x>x_0,\quad p<f(x)<r/q,\quad q<f(y)<r/p,\qquad
       f(f(p))<\sigma=n-y<f(p).                                   \tag{1}
$$
Let the small derivative (1) in [comparison.md](comparison.md) be injective for general stable inputs of slopes $x,y$ and a common $T$ at general smooth data. Suppose further there is a path of admissible rationals in $(1,r)$ with
$$
                 z_0>\sigma,\qquad z_{i+1}>f(z_i)\quad(0\le i<k),
                   \qquad z_k\sigma<r .                          \tag{2}
$$

**Theorem.** Over every infinite field of this characteristic, there is a presentation with $A_e=0$. When $e=D$, the lower bound shows this is optimal. A witnessing family is
$$
          R(t)=\langle (x_i(1+tT))\otimes y_i : 1\le i\le r\rangle
$$
on the general degree-$n$ embedding, with $x_i,y_i$ the evaluation functionals of its pairs. The relation space is identical at all positions.

## Step 1. A short twisted chain

Take a general stable $\Theta$ of rank $c'$ and slope $\sigma$. Then $K=L\otimes\Theta^\vee$ is a general stable bundle of slope $y$. For the length-$h$ endpoint bundle $\mathcal F_h$ in the deformation, the sections of $\mathcal F_h\otimes\Theta^\vee$ are given by the length-$h$ constraints with $K$ in the last site in place of $L$. This holds as well modulo $t^2$ by the ordinary elementary modification and base changes at the preceding sites. The last bond evaluates the final bundle at $y_i$.

Cut this twisted chain after $j$, leaving two sites on the right. At the identity the comparison inputs are the actual bundle $F_{j-1}$ and the fixed $K$. The latter gives a reversed one-step bundle of slope $f(y)$, semistable by admissible interpolation. By (1) and the assumptions on the left endpoint, the interval resolution for $(p,r/q)$ has the two required vanishings on each side. Indeed on the left the degree-$p$ dual lines kill $H^1$ after twisting the endpoint and the slope-$r/q$ dual bundle kills $H^0$. On the right the corresponding two comparison slopes are $q$ and $r/p$ and the bounds are strict. The same resolution gives locally constant rank for the ordinary join in a neighborhood of the identity, exactly as in [middle-deformation.md](middle-deformation.md).

Change coordinates by $1+tT$ on site $j+1$ only. The last pair now uses ordinary first evaluation and ordinary evaluation on $K$. The earlier $j$ sites retain their original varied equations. The joining map uses $x_i(1+tT)$ on the left and $y_i(1+tT)^{-1}$ on the right. Thus its derivative on the kernel modulo the image equals the small derivative of [comparison.md](comparison.md) on $F_{j-1}, K$. To see this directly, the right two-site space is constant in these coordinates, and the ordinary joining map has constant rank on the varying left spaces by the preceding paragraph. The first derivative of that ordinary map contributes zero modulo its image on the kernel. The difference of the two maps has the stated derivative.

Injectivity for this pair follows from injectivity for the small test of slopes $x,y$ by embedding $F_{j-1}$ in sums of stable bundles of slope $x$. Only the left side of the naturality lemma is needed, since $K$ itself is general of the tested slope $y$. Consequently no nonzero section of the twisted endpoint lifts through first order.

## Step 2. Two lattice changes

At length $j+1$ take the splitting between the two slopes, and at length $h$ write $U,V$ for the respective images of its high and low summands. These give the compatible splitting in [endpoint-lattice.md](endpoint-lattice.md), with preceding subspace the sections of the high summand. By (1) the Hom from $\Theta$ into $V$ and the Ext in degree one from $\Theta$ into $U$ vanish. Step 1 therefore gives a new lattice with special endpoint $\widetilde F_h$ of maximum slope at most $\sigma$. At the inner end of this block the ordinary contraction remains evaluation in the new preceding lattice.

For the right outer block use reversed data, changing coordinates on each of its sites by $1+tT$ as in the even central argument. Its effective first-order change is $-T$ on the varied contractions. The same nonempty open condition applies with reversed pairs and $-T$ in place of $T$. These are two open conditions in an irreducible family of common data, so both hold for one choice, with the auxiliary $\Theta$ parameters allowed to vary separately. We get the second endpoint $\widetilde G_h$ with the same upper bound and the corresponding compatibility at its inner end. The two shortened-chain computations here are proofs of properties of the **outer** lattices. No change of the relations at the remaining bonds is required.

## Step 3. The remaining $k$ sites

Use the tensor product of the two new section lattices with the $k$ free letters in between. It still spans the subspace defined by all internal outer-block equations over the fraction field. The remaining $k+1$ constraints on it are regular. Indeed an outermost one contracts with values in the changed preceding lattice by (1) of [endpoint-lattice.md](endpoint-lattice.md). At $k=0$ this holds on both halves of the same constraint. Their specializations are the ordinary paired evaluations of the new endpoints and the $k$ copies of $L$.

Starting from $\widetilde F_h$, adjoin the $k$ letters by the ordinary modification. At step $i$ the maximum slope is strictly less than $z_i$. This starts with (2), and the [strict-input bound](elliptic.md) justified by [general-characteristics.md](general-characteristics.md) gives at most $f(z_i)$ at the next step. The identification of sections with the solutions of the equations is by the kernel definition even if an intermediate evaluation is not onto. At the last bond the opposing maximum is at most $\sigma<r/z_k$. Both bundles thus embed in sums of general stable test bundles of the respective slopes $z_k,r/z_k$. Choose the finitely many summands so that every paired test is invertible by admissibility, as in the comparison lemma. The induced map on the tensor product of the two section spaces is injective, and paired evaluation commutes with bundle maps. Therefore no nonzero vector solves the last constraint. This proves injectivity after reduction of the remaining matrix and hence over the fraction field. The theorem follows by [boundary.md](boundary.md).

## Sizes and computation of the small test

For the two slopes in (1) set
$$
 A=qa-rc,\quad B=a-qA,\qquad A'=pa'-rc',\quad B'=a'-pA'.
$$
For the one-step modified bundles the two ranks are $a,a'$ and degrees $na-rc,na'-rc'$. General smooth small kernel and cokernel dimensions are $rAA'$ and $BB'$ by the interval resolution. A nodal test with the expected kernel dimension and injective derivative suffices by the doubled-matrix argument of [comparison.md](comparison.md). Use the [unequal-degree calculation](one-fixed-join.md) with these separate numerical types.

The two sides use the separate values of $A,B,A',B'$, retaining middle line degrees $p,q$. The higher-rank comparison bundles use balanced splitting and cyclic gluing; the smoothing justification is given in [the eight-generator reduction](eight.md). The [nine-generator path script](lattice_paths.py) checks the inequalities in (2) at nine. For the integral verification and lifting of the comparison matrices in the stated cases see [the integral small cases](integral-small.md), [degree 27](integral-fifteen.md), and [the small odd cases](last-odd.md).
