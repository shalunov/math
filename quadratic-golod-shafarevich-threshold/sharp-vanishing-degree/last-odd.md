# Completing the one-degree bound

**Theorem.** For every $n\ge1$ over every infinite field $K$, with $r=\lfloor n^2/4\rfloor+1$, the minimum first zero satisfies
$$
 D(n)\ \le\ \nu_K(n)\ \le\ D(n)+1,\qquad
 D(n)=\left\lceil\frac{\pi}{\arctan(\sqrt{4r-n^2}/n)}\right\rceil-1.
$$
A dense open of relation spaces attains the minimum. This does not decide which of the two degrees works in general.

The lower bound and genericity are in [boundary.md](boundary.md). For the upper bound use [one-step.md](one-step.md) for the even counts and large odd counts and [short-odd-bound.md](short-odd-bound.md) down through 19. For odd $n\le5$ use [weighted-certificate.md](weighted-certificate.md), for 7 use [seven-uniform.md](seven-uniform.md), and for $9,11,13$ the [ordinary rule](general-characteristics.md) gives $17,20,23$ respectively, with $D=16,20,23$. The arithmetic for these latter counts can be checked by **python3 general-slopes.py 9 13**. It remains to prove vanishing at 28 and 31 for 15 and 17. We prove these two assertions below. 

## The outer argument

Use [outer-blocks.md](outer-blocks.md) at length $D+1=3j+1$, with $p=q+1$, $q=\lfloor n/2\rfloor$, and with
$$
               x=p+1/5,\quad y=q+1/7,\quad \sigma=n-y .
$$
Here $A=q-5$ and $A'=p-7$ are the two section dimensions. The other two dimensions are $B=5p+1-qA$ and $B'=7q+1-pA'$.

| $n$ | $j$ | $h$ | $k$ | maximum at $j-1$ | range at $j$ | $A,A'$ | $B,B'$ | $rAA'$ |
|---:|---:|---:|---:|---:|---|---|---|---:|
|15|9|11|6|$49/6$|$8$ to $393/49$|$2,1$|$27,42$|114|
|17|10|12|7|$257/28$|$14653/1622$ to $2325/257$|$3,2$|$22,39$|438|

The **path** routine in [last_odd.py](last_odd.py) checks the raw spectra by [endpoint-spectrum.md](endpoint-spectrum.md), both subsequent slope sets, the admissibilities and all strict inequalities. It rounds the middle path strictly up on the grid of denominator $10^5$ and then up to admissibility, checking $r-z_k\sigma>0$. The output records the slopes and paths. The finite exceptional classes at equality are avoided as in [chain-monodromy.md](chain-monodromy.md). It remains to prove the small derivative injective in each case.

## Rows on the cyclic graph

Use [integral-cyclic.md](integral-cyclic.md), [integral-graphs.md](integral-graphs.md) and [unequal-graph.md](unequal-graph.md). The two schemes at the cyclic point use
$$
 X^r=\xi^r=1,\qquad Y=X^p,\qquad
              u=(-1)^p \xi,\qquad v=(-1)^q \xi^q .
$$
Never use the pointwise trace here. All averages are constant coefficients in a power basis. For the left and right inputs take chains of lengths $c=5$ and $c'=7$, with charts $(X,Y)$ and $(1/Y,X)$ prior to physical scaling. We specify the rows by the block $j$ and internal component $d$ in the graph formula, where the local degrees are $m,w$ and the ordinary value on a primary section is $\tau^{-mj+d}$ with $\tau=-u/l$ or $-v/l$. The graph formulas and the lifting rules for section counts 2 and 3 are justified at the start of [short-odd-comparison.md](short-odd-comparison.md). The size restriction in its theorem is used for the subsequent interpolation and translate counts, which we replace.

* On the left take the direction $Y^{-4}$ in the displacement $X^p-Y$. For 15 the six first-order pivots lie at $j=3$, $1\le d\le6$, leaving the full blocks $0,1,2$. For 17 the fourteen nonzero-component pivots lie at $j=2,3$, $1\le d\le7$, and the remaining row equation uses $(3,0),(2,8)$. This leaves full blocks $0,1$. These statements follow from the exponent selection in the short comparison. In particular the selected pivots are all in support $[-p(c-1)+q,p-1]$, and in the residue calculation $1\le j'+\ell\le q-2$ including the extra power for the component-zero term. Thus there is no hidden wrap.
* On the right for 17 take $F_{2,6}=1$ in the endpoint calculation of [unequal-lift.md](unequal-lift.md), with $m=8,w=9$. The unit columns span block 6 and $e_{0,-1},e_{0,5}$ (internal index written first on $e$). The eight linear pivots are the shifts of $e_{2,5}$ through seven steps. They fill $d=2,\ldots,7$ in block 5 and $d=0,1$ in block 4. The total is $18=wA'$. Thus we retain blocks $0,\ldots,3$ in full and components 2 through 7 also in block 4. The higher lifted entries will not be needed.
* On the right for 15 there are no high sections. The primary formula (1) of [unequal-graph.md](unequal-graph.md) holds for $A'=1$ directly by the two boundary recurrences, as in (4) of [cyclic-comparison.md](cyclic-comparison.md). The top coefficients in the seven components determine all seven intervening free tops, so the line section space has dimension one. Put $m=7,w=8,K=-m(c'-1)=-42$. In the Hom calculation the zero-endpoint powers restrict the ordinary scalar to $[K+w-1,m]=[-35,7]$. The ratio of the extreme coefficients $K-1,m$ of the primary coordinates is $(-1)^w y_{\rm out}$ by (1) of the graph note, where $y_{\rm out}$ is the local output variable. Comparing with the first component multiplier $1+l^{-w} y_{\rm out}\tau^{-w}$ therefore imposes one linear equation between the scalar's two extreme coefficients. This gives dimension at most 42, hence equality by Riemann–Roch. The zero-endpoint scalar determines the map because the primary vectors span at zero for varying $\tau$. In particular the interior powers used in blocks $0,\ldots,3$ are available and lift by the expected dimension.

The unit ranks on the exact graphs are constant locally by the reverse Hom dimension argument in the graph notes. The first-order pivots supply all remaining ranks, so these row choices are limits of genuine Hom tests, first on the exact right graph and then off it. The two transverse parameters and arbitrary higher-order changes are allowed by [integral-graphs.md](integral-graphs.md). The actual derivative is taken with disjoint lists, with scaling $\rho$ on the second physical chart. To test rank we pass to the cyclic point and clear the uniform collision pole there.

## Projected group

Use the single physical endomorphism of [unequal-separation.md](unequal-separation.md)
$$
          a\longmapsto \lambda g_0\,a(0)
                   +\sum_{i=1}^{A-1}g_i\,a(z_i)
$$
with general interior outputs and general distinct nonzero points. For 15 the right primary group is the whole test. For 17 the right high group has image in the two right value spaces, each of dimension eight. The value maps are jointly surjective on the limiting right tests since blocks 0 and 1 interpolate two points in each component. By openness we can project away those spaces on the exact right graph and lift all tests in the limiting common kernel. At collision the condition on each right coefficient polynomial is vanishing at $-z_1,-z_2$. Use the polynomials
$$
              W^{j'} (W+z_1)(W+z_2)
$$
in the block variable $W$, with $j'=0,1$ in all eight components and $j'=2$ in components 2 through 7. These use only the available blocks.

Pass to the leading minor in $\lambda$ by dividing the primary-primary columns by $\lambda$ and letting $\lambda$ tend to infinity. They now use only $g_0$. Left high sections have zero ordinary scalar and vanish at zero, so they use only the other outputs. Choose their basis by interpolation at the $A-1$ points, separately at each label. In all retained columns the right block dependence is just $(t')^{-qj'}$ with $t'=-v/l$. This includes the right varied term at zero. Thus for 17 the displayed projection supplies the same factor $\prod_i((t')^{-q}+z_i)$ throughout, which is a unit on the finite label algebra at general points. Remove it.

The remaining formulas are exactly (2) and the preceding expressions in [forty-nine-projection.md](forty-nine-projection.md), with these $p,q$. The parity convention uses $v=(-u)^q$, so $(-1)^p v^{-p}=u$ in both cases. In particular the right pole has coordinate $x$ with companion $x^{-q}$, and the two varied terms of the primary calculation **add** after clearing the pole. Take $l=1$ and now let all $z_i$ tend to zero, after the interpolation of the high basis. The left high entries have block factor $(-z_i)^j$, so only $j=0$ survives there. No division by a difference of coincident points is made after this specialization.

The function **varied** computes (2) of that note, using $[1]_x$ after power reduction. Its primary option multiplies by $P_m(\tau x^{-w})$ with $P_m(t)=1+\cdots+t^m$ including the constant 1, and its high option multiplies by $x-z_i$. **projection** then pairs the rows, forming $M N'+N M'$ for the primary group and $M N'$ for each left high entry. It writes the $r$ coefficients of each product in $\xi$. The matrices are $672$ by $114$ and $396$ by $219$. The verified maximal minors below prove full rank in all characteristics. This completes the small test for 15 and leaves the unprojected right high group for 17.

## Five ordinary moments and the right high group for seventeen

On the exact right graph we have the opposite graph for the left input. We require $T=5$ ordinary moments in each of its three independent coordinates, uniformly for the label algebra. Here is an integral certificate replacing the numerical inequality in [integral-graphs.md](integral-graphs.md). In the endpoint proof of [opposite-graph.md](opposite-graph.md) with the unequal substitutions of [unequal-graph.md](unequal-graph.md), the needed number of consecutive blocks is
$$
                  b=q+T+1=14,\qquad bA=42\le a=46 .
$$
Any dependence gives a zero-endpoint path and hence $C(x)$ of degree at most $q(b-1)+A-1=106$ such that $S C$ has only residues $0,1,2$ modulo 8, with
$$
                S(x)=1+x^{73}+\sum_{i=9}^{64} s_i x^i .
$$
All these coefficients are independent by the $K_{d,k}$ formula, with $1\le d<p$, $0\le k<q$. Therefore it suffices that the 69 powers
$$
            x^{8j+e},\qquad 0\le j\le22,\quad 0\le e\le2
$$
be independent modulo $S$, since they include every possible term of $SC$ up to degree 179. The routine **Smini** certifies this with a $73$ by $69$ reduction matrix. Thus $SC=0$ and the path inputs vanish by residue decomposition. The rest of the moment proof uses only this independence, the signed-shift specialization giving controllability, and dimension counts. More explicitly take $\Gamma$ vanishing on $J$ and the blocks through $P^{11}I$ and use $\Gamma P^d$ for $0\le d\le4$. The simultaneous isomorphisms at the finitely many residue labels follow by independence through $P^{13}I$ and hold over the finite label algebra by invertible determinant. This gives five moments in each coordinate.

For the right high group $A'-1=1$. After separating the two independent value spaces, divide each contribution by $z_i$ from its unique high power. The left ordinary moments can be read in separate coordinates by the preceding paragraph. The corresponding label multipliers are $U^j$, $0\le j<5$, up to row units, with $U=-1/u=\xi^{-1}$. Thus it suffices to test the right entries separately for each of the three copies. This test no longer contains the auxiliary choice of $\Gamma$ or the left bases, so we may pass to cyclic marks for its rank. Clear the collision and let $l\to\infty$ as in the unprojected test of [unequal-separation.md](unequal-separation.md). The required rows are, for the two points,
$$
       U^j D_d(g_i,z_i;U),\quad 0\le j<5,\quad 0\le d<8 ,
$$
with $D_d$ as in equation (2) of [odd-moments.md](odd-moments.md). The expression itself follows by substitution and $P_q(t)(1-1/t)=t^q-t^{-1}$, with no size or separability restriction. Use only that formula, without its subsequent large-index estimates. The coefficient calculation **high** uses the limiting polynomial values $z_1=0,z_2=1$, after the divisions above. The resulting $80$ by $73$ matrix has full column rank over every characteristic for at least one of the two choices of outputs. The three independent coordinates therefore give rank 219 on the right high group.

## Exact arithmetic and conclusion

Run **python3 last_odd.py** using python-flint (tested with 0.9.0) and the two path files. The script has three literal lists of coefficients in $-1,0,1$. Each matrix takes the required prefix of its list, for the outputs in order of increasing index and then increasing degree, or for $S$ in increasing degree. The row selectors are first independent rows modulo 2 on list zero and modulo 10007 on subsequent lists. The verifier takes the selected determinants over the integers.

| Matrix | order | lists | gcd of determinants |
|---|---:|---|---:|
|15 projected|114|0,1|1|
|17 projected|219|0,1|1|
|17 interpolation|69|0,1,2|1|
|17 high|73|0,1|1|

See the transcript for the signed determinants. Each test thus supplies a nonempty open in each characteristic. For 17 the use of different limits is legitimate since the projected rank and the rank on the right high columns are open conditions in the same irreducible parameter space on the exact right graph. The left ordinary moments hold for general marks there, since the higher coefficients of the transverse path can be taken independently. The right high columns are killed by the projection and the remaining columns are independent after it. Thus one common endomorphism gives all 438 independent columns. The lift off the graph, return to honest comparison inputs, smoothing, and reversal use the same open rank and ordinary dimension arguments as [short-odd-comparison.md](short-odd-comparison.md). This proves both small derivative assertions. The two outer blocks therefore give the claimed vanishing for homogeneous quadratic relations, completing the theorem.
