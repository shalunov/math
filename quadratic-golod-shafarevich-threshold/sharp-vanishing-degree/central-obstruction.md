# First variations can all fail at an even central join

The [small comparison](comparison.md) is sufficient. There is also a converse obstruction to a **first-order** proof at certain common elliptic presentations, even allowing all quadratic perturbations rather than only changes of identification.

Let $n=2m$, $r=m^2+1$, $D=2j$ with $j\ge4$. Work at general common elliptic data in any characteristic. Suppose the raw endpoint slopes in both orders are greater than one through length $j-1$, and in $[m,r/m]$ at length $j$. As in [endpoint-spectrum.md](endpoint-spectrum.md), constituents at the endpoints at length $j$ must avoid the fixed exceptional classes of the central interval resolution. Let the maximum slope at length $j-2$ be $a/c$ in lowest terms with multiplicity $t$ in the raw multiset. Set
$$
                   d=na-rc,\qquad w=nd-ra .
$$
Then for the simultaneous adjacent contractions $M$ on $H^{\otimes 2j}$ and **any** first-order variation $\Delta$ of those contractions,
$$
    \dim\ker\big(\ker M\xrightarrow{\ [\Delta]\ }\operatorname{coker}M\big)
                         \ \ge\ t^2(w^2-rd^2).                       \tag{1}
$$
The variations at distinct bonds may be chosen independently. A positive right side obstructs the first-order test. It leaves higher-order rank and other presentations open.

## Localization

Use the matching complex of [two-joins.md](two-joins.md), here with just one distinguished join after site $j$. Its degree-zero cohomology is $\ker M$. The derivative of the degree-zero differential always maps this kernel to cycles in degree one, by differentiating the identity that the differentials square to zero. This holds for independent changes of the quadratic contractions as maps to their fixed $r$-dimensional targets.

By (2) and (3) of [middle-deformation.md](middle-deformation.md) every kernel vector is a sum of products $s_\ell(f_\ell\boxtimes g_\ell)$ with the two length-$j$ blocks twisted at the center by $P_\ell^\vee$ and $Q_\ell^\vee$. For each summand the complex without the center bond and with those twists has zero $H^1$. Indeed pushing each block toward the center gives the corresponding endpoint bundle tensored with the indicated dual line. All intermediate evaluations are surjective and the final $H^1$ vanishes by the slope condition and exclusion at equality. Equivalently these pushforwards follow successively from the two-term complex of elementary modification. The center twists on the free sites give positive lines, so taking sections computes this complex.

Multiplication by $s_\ell$ is a cochain map from that omitted-bond complex to the full complex, zero on components with the center matched. Evaluate the section on any center sites already used by a neighboring match. The new contraction across the center is zero since $s_\ell$ vanishes on the pairs. Any variation supported outside the three bonds $j-1,j,j+1$ commutes with this map, as it acts on disjoint positions. Its effect on a kernel vector therefore has zero class by the omitted-bond $H^1$ vanishing. Thus only these three bonds contribute to the first variation.

## Restriction to the maximum-slope pieces

Let $C,D'$ be the top Harder–Narasimhan subbundles of the two actual length-$(j-2)$ endpoint bundles. Each has rank $tc$, degree $ta$ and $ta$ sections. Form the matching complex for the six sites
$$
                      C,\quad L,\quad L,\quad L,\quad L,\quad D'.
$$
On the first bond the ordinary map evaluates the first site at $x_i$ and the second at $y_i$, with target the direct sum of the indicated fibers. Reverse at the last bond, keeping the order $x_i,y_i$. Use the given three variations on the interior bonds only.

There is a map of complexes to the original length-$2j$ complex. Replace the first free site by its section in the original block and the matched first site by the map of fibers into the preceding length-$(j-3)$ section space. The latter is available because the modification points in the forward recursion are the $y_i$ and the fibers used here are at the distinct $x_i$. Do the reverse on the right. Set components with matches internal to the expanded outer blocks to zero. All added internal differentials vanish on the relevant section spaces. The boundary evaluations agree by construction. This map is injective on degree zero and commutes with the three interior variations. Hence a kernel for the smaller first variation gives one of at least the same dimension for the original problem.

Compute the cohomology of the six-site complex by cutting at its middle bond. Each outer half of length two or three, starting at $C$ or $D'$, is concentrated in degree zero. In detail, the top Harder–Narasimhan subbundle splits on a smooth elliptic curve, and all successive ordinary modifications respect direct sums. Thus its next two images are summands of the actual endpoint bundles at $j-1$ and $j$. The evaluations required at the previous steps are surjective and all higher cohomology vanishes. The dimensions of the two-site and three-site spaces are $td$ and $tw$ by the ranks and degrees of the modifications. The terms with the middle bond matched form the tensor product of the two-site complexes with the bond target, shifted by one. The quotient is the tensor product of the three-site complexes. Therefore only cohomological degrees zero and one occur and
$$
                    \dim H^0-\dim H^1=(tw)^2-r(td)^2.
$$
The first variation maps $H^0$ to $H^1$, proving (1).

## Two concrete failures

The [raw recursion](endpoint-spectrum.py) gives the following inputs.

| $n$ | $j$ | $a/c$ at $j-2$ | $t$ | $d$ | $w$ | $w^2-rd^2$ |
|---:|---:|---:|---:|---:|---:|---:|
|8|6|$146/31$|5|641|2646|16339|
|26|20|$314792/23857$|340662616545280|4128902|53836812|270932970664|

The slope conditions hold. At $n=8$ the last slopes range from $4$ to $2646/641$, and at $n=26$ from $336391/25812$ to $26918406/2064451$. The first-order kernels thus have dimension at least 408475 and $270932970664\cdot340662616545280^2$, respectively. These lower bounds concern variations at the specified data only.
