# Two separated joins and the order of the first possible rank certificate

Work in any characteristic with the generic common elliptic presentation. Use $p,q,r,t,b,u,A,B,C_*$ from [sector.md](sector.md). Here $n\ge5$ is odd, $t=3$ and we assume $C=C_*$. We consider lengths $d=3b$ and $3b+1$. They include the target degree when $u=0$ or $1$. The statements about the kernel and first-order rank below are unconditional under these hypotheses. The final higher-order tests are sufficient conditions whose ranks still have to be proved.

Let $W=A_d^*$ and let $M$ be the simultaneous matrix of all adjacent contractions in degree $d$, so $W=\ker M$. Write $\mathcal J$ for the subspace of its cokernel satisfying compatibility at disjoint pairs, defined precisely below. Set $a=(nA+B)/r$.

**Theorem.** Two distinguished bonds, after sites $b$ and $d-b$, give the following descriptions.

1. At $d=3b$ there are subspaces $W_L,W_R\subset W$ spanning $W$, with intersection $W_{LR}$, and
$$
 \dim W_{LR}=r^2 A^2 a,\quad
 \dim W_L/W_{LR}=\dim W_R/W_{LR}=r A^2 B,\quad
 \dim\mathcal J=B^3.
$$
The first variation of $M$ from **any** quadratic deformation vanishes on $W_{LR}$ modulo the image of $M$. This holds even for independent changes at every bond. On $W_L$ the first variation depends only on the three bonds consisting of the left distinguished bond and its immediate neighbors. On $W_R$ use the three on the right.
2. At $d=3b+1$ let $W_{LR}=W$. Here
$$
 \dim W=r^2 A^3,\qquad
 \mathcal J\supset \mathcal J_L\oplus\mathcal J_R,\qquad
 \dim\mathcal J_L=\dim\mathcal J_R=r AB^2,\qquad
 \dim \mathcal J/(\mathcal J_L\oplus\mathcal J_R)=B^2(nB+rA).
$$
The first variation on $W$ takes values in $\mathcal J_L\oplus\mathcal J_R$ and uses only the same two triples of bonds. In particular a first-order injection is impossible if $r A^2>2B^2$.

The subscript $L$ on $W_L$ denotes factors fixed at the left join. On $\mathcal J_L$ it denotes the image with the right join fixed, which is where the left variation lands. These are obstructions to a first-order method based at this presentation. They impose no additional lower bound on arbitrary presentations.

## Simultaneous equations as a cochain complex

Index the bonds by $1,\ldots,d-1$. At every bond use the contraction
$$
                  H\otimes H\longrightarrow K^r,\qquad
       H=H^0(E,L),\qquad f\longmapsto(f(x_i,y_i))_{i=1}^r,
$$
with trivialized fibers. A matching is a subset of bonds without consecutive elements. In degree $j$ take the direct sum over matchings of size $j$ of tensor products with a copy of $K^r$ for each matched bond and $H$ for each unmatched site. The differential adds one disjoint bond by contraction with sign $(-1)^s$ where $s$ is the number of existing bonds strictly to its left. Disjoint contractions commute, so this is a complex even for arbitrary independent linear changes in the bond matrices. In degrees zero and one the cohomology groups are $W$ and $\mathcal J$ respectively. The degree-zero differential is $M$.

For the point presentation this complex computes the sheaf cohomology on $E^d$ of $L^{\boxtimes d}$ times the product of the pulled-back adjacent ideals $I_Z$, $Z=\{(x_i,y_i)\}$. Indeed use $[\mathcal O\to\mathcal O_Z]$ on every pair. At any point the nontrivial conditions are on disjoint pairs of variables since the two coordinate lists are disjoint. Thus the tensor of the resolutions represents the product ideal, with no higher Tor. Terms with adjacent matched bonds are zero. Every remaining term is acyclic for higher cohomology by positivity on the free coordinates. This argument also works when omitting certain bonds and changing endpoint bundles, provided the new free-site bundles have positive slopes and no higher cohomology.

## The resolutions at the two joins

Write the three block lengths as $b,k,b$, with $k=b$ or $b+1$. Apply [interval-resolution.md](interval-resolution.md) to the first join for $(p,r/q)$ and to the second for $(q,r/p)$. Both intervals are maximal by the same determinant-one argument as for the last gap of the first sector. At each join there are two terms. Use types $0$ and $1$ respectively for the target and the source of its resolution, in cohomological positions $0,-1$.

* Type 0 is a sum of $r$ exterior products of **dual lines**, the original lines having degree $p$ on the outer side and $q$ on the middle side. The map to $I_Z$ uses the respective vanishing sections.
* Type 1 is one exterior product of duals of stable bundles of degree $r$, of rank $q$ on the outer side and $p$ on the middle side.

Resolve these two ideals while retaining all conditions internal to the blocks. The two resolutions can be used together because the same local disjointness gives absence of higher Tor. For fixed types and fixed summands each term is an exterior product on the three blocks. The type-0 factors give actual maps into the matching complex by multiplication by the corresponding vanishing section and putting zero on matchings containing the omitted join. More precisely, on any matching avoiding the join use the restriction of that section, including evaluation at any of its sites already used by an adjacent match. These are cochain maps. The missing differential across the omitted join is zero by vanishing on $Z$. When the bonds in its triple are unchanged, the map still commutes with any changes elsewhere, because those contractions act on disjoint tensor positions.

We compute the cohomology of the three blocks with these endpoint twists. For each outer block type 0 gives only $H^0$, of dimension $A$, and type 1 only $H^1$, of dimension $B$. For the middle block the table gives the Euler characteristic per choice of summands, with all cohomology in degree zero for a positive entry and degree one for a negative entry.
$$
\begin{array}{c|rrr}
   &00&01\text{ or }10&11\\\hline
 k=b &a&A&-B\\
 k=b+1&A&-B&-(nB+rA)
\end{array}                                                      \tag{1}
$$

### Justification of the block calculation

Use the matrices of [sector.md](sector.md), writing $M_0$ for its two-by-two matrix $M$ to distinguish it from the differential, and $d_0=(1,0)^{\mathsf T}$. For a chain pushed successively to its last site, the endpoint bundle can be computed before the last twist. Whenever the preceding endpoint has slopes above one, the pushforward has no higher terms. Indeed individual evaluations are then surjective and the previous bundle has no higher cohomology. Applying the adjacent ideal condition gives exactly the elementary modification sequence of [elliptic.md](elliptic.md). Rank and degree evolve by $M_0$ in degree-first column coordinates. Opposite-direction propagation uses the reversed pairs.

The first-passage assumption says that all paths starting at $d_0$ hit $Sd_0$ at step $b$ or $b+1$. Hence the raw slopes at step $b$ lie in $[p,r/q]$. They cannot be below $p$ since there has been no earlier hit. Above $r/q$, splitting would retain some positive weight strictly above $r/q$, which cannot all arrive at $p$ one step later. At all earlier positive steps the raw slopes are at least $r/q$, since even one split giving $p$ earlier would contradict the support assumption. Thus the outer blocks have the claimed cohomology by twisting the final column $(c_b,c_{b-1})^{\mathsf T}$ by degree $-p$ or by a stable bundle of rank $q$ and degree $-r$.

For the middle block let the two types be $\alpha,\beta\in\{0,1\}$. Its initial site has column $M_0^\alpha S d_0$ since the positive input after the first twist is either $(p,1)$ or $(np-r,p)$. On the final site the Euler functional is $(1,-q)M_0^\beta$. Thus its Euler characteristic is
$$
                      (1,-q)M_0^{k-1+\alpha+\beta}S d_0.         \tag{2}
$$
Since $S$ commutes with $M_0$, the identity $M_0^b d_0=B(p,1)^{\mathsf T}+A(r,q)^{\mathsf T}$ gives values $A,-B$ at exponents $b,b+1$. The recurrence then gives $a$ and $-(nB+rA)$ at exponents $b-1,b+2$. In particular $a$ is integral and positive.

For the slope assertions start at $Sd_0$ and use the second sector. The first step is unsplit since $M_0d_0$ has admissible slope $n$ in the first sector. This also permits starting directly at $M_0Sd_0$ for $\alpha=1$. At exponents through $b-1$ the raw slopes are at least $r/p$, at $b$ they lie in $[q,r/p]$, and at $b+1$ they lie in $[q-1/q,q]$. The last interval follows by applying the next step to the two endpoints at $b$. In particular all slopes before any intermediate pushforward are above one. Compare the final raw slopes for exponent $k-1+\alpha$ with $q$ for $\beta=0$ and $r/p$ for $\beta=1$ to get the indicated cohomological degrees.

Here and in the outer calculation, equality at the twisting slope causes no exception. Take the unshifted pairs over the constant field and the generic parameters $w,v$ as in [endpoint-spectrum.md](endpoint-spectrum.md). In forward propagation the first twist of the middle block is a constant dual bundle pulled back by $t_v$ and tensored by $L$. The first determinant form thus uses the pre-twist slope $-q$ or $-r/p$. Subsequent pre-twist slopes along any branch are strictly decreasing as in the proof there, so the same chain argument gives nonconstant determinants. The last comparison bundle on the first coordinate of a join is constant. In the reversed computation replace each site coordinate $z$ by $z+v$. Then the line is $t_{-v}^*L$, the reversed pairs have translation parameter $-v$, and the comparison bundle becomes constant as well. Stability at equal slope therefore rules out a nonzero Hom to or from the comparison bundle. The strict comparisons follow from slope inequalities and Serre duality. This proves (1) without a tensor semistability assumption in positive characteristic.

## The resulting filtered spaces

By Künneth, the cohomological positions and dimensions in the two-join calculation, **including** the horizontal shifts $-\alpha-\beta$, are as follows.

| $k$ | $00$ | $10$ | $01$ | $11$ |
|---|---|---|---|---|
| $b$ | $H^0$, $r^2 A^2 a$ | $H^0$, $r A^2 B$ | $H^0$, $r A^2 B$ | $H^1$, $B^3$ |
| $b+1$ | $H^0$, $r^2 A^3$ | $H^1$, $r AB^2$ | $H^1$, $r AB^2$ | $H^1$, $B^2(nB+rA)$ |

There is no possible nonzero differential on this page or later. Each such differential would increase total degree by one and move to a column with fewer type-1 terms. The same argument applies to each of the two subcomplexes keeping one join fixed at type 0 and also to their intersection with both joins fixed. In particular the maps of these subcomplexes to the full complex are injective on cohomology. One can see this by taking associated graded spaces for the column filtration. The induced maps there are inclusions of direct summands after the above degeneration. The same calculation proves that the two one-join images intersect exactly in the two-fixed-join image. These maps are the multiplication maps already described, by the comparison of the ideal resolutions with the point-evaluation complexes. Thus the table proves the asserted dimensions with $W_L$ obtained from types $00,01$, $W_R$ from $00,10$ and $W_{LR}$ from $00$. For $k=b+1$ use $00,10$ and $00,01$ on $H^1$ to define $\mathcal J_L,\mathcal J_R$.

## Localization of the derivative

For an infinitesimal change of the contractions let $\Delta$ denote the resulting degree-one operator on the matching complex. Its restriction to degree zero is the corresponding change in $M$. All differentials depend linearly on the given contractions. Since they still square to zero, $\Delta$ takes cycles to cycles and boundaries to boundaries at the original differential, up to the sign from degree one. Write
$$
               \partial: W\longrightarrow\mathcal J,
               \qquad x\longmapsto[\Delta x].
$$
Split $\Delta=\Delta_L+\Delta_R+\Delta_I$ by the two triples of bonds and their complement. The triples are disjoint since $k\ge b\ge3$. For example $\Delta_L$ respects the multiplication maps with the right join fixed, in the sense that applying it after such a map equals applying the corresponding perturbation first on the omitted-join complex. This is precisely the commutation proved above. $\Delta_I$ respects both joins.

At $k=b$ a class in $W_L$ comes from the subcomplex with the left join fixed. Thus both $\Delta_R$ and $\Delta_I$ map it into the corresponding image on $H^1$, which is zero. The only potentially nonzero contribution on $W_L$ is from the left triple. Interchanging left and right gives the other assertion. On $W_{LR}$ all three contributions vanish separately. At $k=b+1$ all of $W$ comes from $00$, so $\Delta_L$ maps it into $\mathcal J_L$, $\Delta_R$ into $\mathcal J_R$, and $\Delta_I$ into zero. This proves the first-order assertions with the indicated side convention.

## A sufficient test using only the two triples

Choose one linear perturbation of the ordered quadratic relations and use the same perturbation at **every** bond. All the operators below are evaluated in the original complex. Independent perturbations at the triples would not suffice to conclude homogeneous attainment.

At $k=b$, suppose the first variation has kernel exactly $W_{LR}$. For $x\in W_{LR}$ solve
$$
       M h_L=-\Delta_L x,\qquad M h_R=-\Delta_R x
$$
with $h_L$ in the degree-zero image with the right join fixed and $h_R$ in the corresponding image with the left join fixed. These solutions exist by vanishing of $H^1$ for the respective subcomplexes. Use a linear choice. Test the map
$$
  W_{LR}\longrightarrow\mathcal J/\operatorname{im}\partial,\qquad
      x\longmapsto[\Delta_L h_R+\Delta_R h_L].                    \tag{3}
$$
Its injectivity suffices for vanishing in this degree.

At $k=b+1$ let $K_1=\ker\partial$. For $x\in K_1$ solve the very same equations with the same fixed-join requirements. Indeed $\Delta_L x,\Delta_R x$ separately have zero class by the direct sum assertion, and each omitted-join map is injective on cohomology. A sufficient test is injectivity of
$$
   K_1\longrightarrow \mathcal J/(\mathcal J_L\oplus\mathcal J_R),\qquad
       x\longmapsto[\Delta_L h_R+\Delta_R h_L].                   \tag{4}
$$

To prove both statements, also solve $M h_I=-\Delta_I x$ in the two-fixed-join image, possible since $00$ has zero $H^1$. Then $h=h_L+h_R+h_I$ solves $Mh=-\Delta x$. The full second obstruction is $[\Delta h]$ modulo $\operatorname{im}\partial$, independent of the solution, since two solutions differ by a class of $W$. Each diagonal term $\Delta_i h_i$ and each symmetric pair $\Delta_i h_j+\Delta_j h_i$ is closed by the identities among coefficients of the independently varied differentials squaring to zero. Except for the pair in (3) and (4), these closed combinations already come from the cochains with at least one fixed join. To check closedness there, take the common lift of $x$ from $00$. For each equation choose its solution inside the specified subcomplex before applying multiplication. The coefficient identities apply directly there as well, including for combinations involving $h_I$, whose lift can always be taken from $00$. The corresponding cohomology images therefore vanish at $k=b$ and lie in $\mathcal J_L\oplus\mathcal J_R$ at $k=b+1$. This identifies the displayed tests with the full second obstruction, or its stated projection.

Finally a nonzero kernel over the rational function field of the perturbed matrix $M+\epsilon\Delta$ would give a formal series solution with nonzero constant term by clearing denominators and dividing out common powers of $\epsilon$. Its constant term must belong to $K_1$, and the second obstruction must vanish there by the coefficient of $\epsilon^2$. This contradicts the injective test. This argument works in every characteristic and gives the usual open-rank conclusion of [boundary.md](boundary.md).

## Numerical consequences

For $n=7$ one has $b=4$, $r=13$, $A=15$, $B=116$, $a=17$. At the target $12$ the dimensions of the three pieces of $W$ are $646425,339300,339300$, with $\dim\mathcal J=1560896$. Thus $646425$ dimensions necessarily escape every first variation, irrespective of the direction. For $n=39$ the target is $70=3\cdot23+1$, with the ordinary polynomial by [sector.md](sector.md). The recurrence gives $2B^2<r A^2$, so a first-order test is also insufficient there. None of these rank limitations excludes attainment away from this presentation.
