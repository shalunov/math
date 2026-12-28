# A sufficient test with one join fixed in odd dimension

Use $n=2q+1$, $p=q+1$, $r=pq+1$, $D=3j+1$, and suppose the first-passage polynomial is $C_*$ in [sector.md](sector.md). In the notation of [two-joins.md](two-joins.md) the three block lengths are $j,j+1,j$. Assume $j\ge3$. Let $x_0$ be the largest raw endpoint slope at length $j-1$ in [endpoint-spectrum.md](endpoint-spectrum.md). Write
$$
                S(x)=p-\frac{1}{x-q},\qquad f(x)=n-\frac r x .
$$
This $S$ is the fractional linear action of the sector matrix.

**Lemma.** Choose admissible rational slopes $x>x_0$ and $y>S(x_0)$ with
$$
          p<f(x)<r/q,\qquad q<f(y)<r/p .
$$
Use stable comparison bundles of these slopes on the two sides of a small test (1) of [comparison.md](comparison.md). If its induced derivative is injective at the general smooth data, then the unrestricted minimum is $D$ in this characteristic over every infinite field.

**Proof.** Consider the right join fixed at type zero. For each of its $r$ summands the line on the middle block has degree $q$ before dualization. The line at the **last** site of the middle block has therefore become $L$ tensored by that dual, of degree $p$. For this summand the complex is a product of the twisted right outer block and a chain of length $2j+1$ with a single join after the first $j$ sites. The right outer block is concentrated in degree zero, as shown in [two-joins.md](two-joins.md). In that note the direct sum of these products maps isomorphically onto the entire degree-zero cohomology of the original chain and injectively into its degree-one cohomology with image $\mathcal J_L$. The opposite contribution lies in $\mathcal J_R$, meeting $\mathcal J_L$ trivially. A first variation injective on each remaining single-join kernel therefore suffices, provided it is the left-triple contribution of the same global deformation.

For the remaining single join the initial forward block of length $j$ has endpoint slopes in $[p,r/q]$. The reversed middle block starts at the degree-$p$ line, and after $j$ steps has slopes in $[q,r/p]$. Before the last step the respective maximum slopes are $x_0$ and $S(x_0)$. Indeed the degree-$p$ initial column is $S(1,0)^t$ in the sector notation, and splitting and ordinary updates commute with passage between the two sectors before reaching the boundary. The initial degree-$p$ site corresponds to exponent zero in this indexing. All required previous slopes are greater than one. Nonconstant determinant parameters at equality for the twisted block and for the ordinary block follow exactly as in the justification of table (1) of [two-joins.md](two-joins.md).

Apply the single-join argument of [middle-deformation.md](middle-deformation.md) with unequal lengths and interval $(p,r/q)$. The resolution has lines of degrees $p,q$ and stable bundles of degree $r$ and ranks $q,p$ on the respective sides. The preceding bounds give the same cohomological vanishings for that resolution. Through the two blocks the dimensions are fixed locally because the intermediate modification maps are surjective and the resulting bundles have $H^1=0$, open conditions starting at the outermost sites. On the initial block use the contractions with $x_i(1+tT)$ in the left position. On the middle block change coordinates by $1+tT$ on all sites **except** the last twisted site. Thus on every internal middle bond the first evaluation becomes the ordinary $x_i$, and the second becomes $y_i(1+tT)^{-1}$ or remains the ordinary twisted evaluation at the last site. This leaves ordinary bundle modifications available in reverse order. At the remaining join the derivative modulo the ordinary image is precisely the difference in (1) of [comparison.md](comparison.md). As before the derivatives of the internal moving bases are accounted for by the constant rank of the ordinary join.

Here the global infinitesimal change of each original bond is the change in the first evaluation only, $x_i\mapsto x_i+t x_iT$. To check agreement with the localized test, on the shortened chain apply this change at each bond, including the last one with twisted second evaluation. The contribution outside the triple of the remaining join is zero on the kernel by the omitted-bond multiplication argument of [central-obstruction.md](central-obstruction.md). That argument only requires the two single-join endpoint vanishings just checked. In particular it does not require the rightmost twist to be preserved by arbitrary changes of the full original word space. On the triple the two changes coincide and commute with multiplication by the right join section. This proves the required agreement.

Finally use the naturality lemma of [comparison.md](comparison.md) with the two respective pre-last bundles. Both strict slope inequalities hold and all finitely many twisting choices can use the same comparison data. The resulting injections prove injectivity of the left-triple contribution, hence of the full first variation. The full-rank conclusion follows by taking the minor over the perturbation parameter. This uses only one common quadratic deformation.

## Numerical form of the small test

For $x=a/c$, $y=a'/c'$ in lowest terms write $d=na-rc,\ d'=na'-rc'$. The general smooth comparison has dimensions
$$
 \dim\ker M=r(d-pa)(d'-qa'),\qquad
 \dim\operatorname{coker} M=(ra-qd)(ra'-pd').
$$
Indeed use the respective stable comparison bundles, interpolation and the interval resolution as above. The proof of specialization in [comparison.md](comparison.md) applies verbatim with source of dimension $dd'$.

For $a=pc+1$ take $y=S(x)$, so $c'=c+1$ and $a'=q(c+1)+1$. Both kernel factors are $A=q-c$ and both cokernel factors are $B=a-qA$. Necessarily $B^2\ge r A^2$ for this sufficient test. The dimensions alone give no rank assertion.

