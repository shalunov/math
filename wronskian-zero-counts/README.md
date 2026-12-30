# Transverse zeros of Laurent sums on covers and simultaneous exponential equations

[Read the manuscript (100 pages)](wronskian.pdf) · [TeX master](wronskian.tex) · [Companion on meromorphic poles](puiseux.pdf) · [Independent checks](checks.md)

[The companion (24 pages)](puiseux.pdf) concludes in [Section 37](37-good-count.tex) with a criterion for transverse hits near a pole, all positive powers in their count, and angular versions. For the total count with bounded error start on page 16.

Research note, 27–28 December 2026. The starting point is the [cylindrical fourfold argument in Appendix A](https://github.com/shalunov/math/tree/main/exponential-algebraic-closedness-surfaces). The note gives written proofs and examples in the stated scope; it does not claim full exponential-algebraic closedness or priority over related work. For the reusable result start on page 4. For the new example in exponential-algebraic closedness (EAC) start on page 44 and continue on page 63.

## What the curve argument gives

Let $t:Y\to\mathbb C$ be finite and proper with $Y$ connected. Take phases $u$ in a meromorphic differential field $L$ on $Y$ containing $\mathbb C$, closed under $d/dt$. Require $\exp(m\cdot u)\notin L$ for every nonzero integral row $m$. This is equivalent to injectivity of Laurent evaluation. Let $G$ be squarefree and a nonunit over $L$. A prescribed algebraic exclusion must contain no component of $G=0$.

* At a pole $u=a s^{-d}+\cdots$, the number of good hits in a fixed expanding annulus in $1/s$ has a positive term of order $R^d$ precisely when the numbers $\nu\cdot a$ for exponents in the support are not all equal. Section 2 gives its constant. This local result needs no growth assumption at infinity.
* For holomorphic phases take $T$ to be the circular mean of the sheet sum of $\|\operatorname{Re}u\|_\infty$ and $J$ the corresponding mean of the support function of $G$. The logarithm of the radius, the reduced weighted count of branch and excluded base values, and the characteristic of each field element must be $o(T)$ along the same radii. For admissible inward shifts the weighted counts satisfy

$$
J(r-\eta)-o(T(r))\ \le\ N_{\rm good}(r)\ \le\ N_{G(\exp u)}(r)\ \le\ J(r)+o(T(r)).
$$

Here $0<\eta\le 1/4$ and $\log(1/\eta)=o(T(r))$. With a negligible inward difference and positive upper limit of $J/T$, infinitely many good hits follow. They are simple and avoid the prescribed set. One can impose both moving and frozen-coefficient transversality. An inverse Wronskian yields the lower count. A small-support Wronskian bounds the lost multiplicity.

### A quantitative result for exponential towers

[Section 24](24-tower-labels.tex) takes a component of a monic algebraic cover of a finite tower $v_i=\exp p_i$ of entire rational expressions in $t$ and earlier $v_j$. Use $L=\mathbb C(t,v,z)$ on that component. Suppose $U(r)\ge2+r$ is nondecreasing, $\max_i M(8r,p_i)\le U(r)^C$ and $\log U(2r)=o(\log(2+T(r)))$. Then at **every** large radius both ordinary and weighted losses for fixed $G$ are $O_\epsilon(T(r)^{1/2+\epsilon})$, uniformly in coprime tests in a fixed finite-dimensional space. This includes the counts of common zeros with orders. With both equations varying the ordinary estimate persists. For uniform weighted estimates then subtract the count at radius one. Example 24.4 rules out an ordinary $O(\sqrt T)$ bound and shows how a moving target can produce many common zeros.

[Section 25](25-constant-targets.tex) gives a stronger reduction. Suppose the transcendence degrees over $\mathbb C$ of $\mathbb C(u)$ and $\mathbb C(p)$ add in their compositum. Outside the fixed torus values satisfying every equation identically over $L$, common zeros cost only $O(U(2r)^C)$. For example, if $u_i=\exp(\alpha_i t)$ for rationally independent frequencies and $L=\mathbb C(t,u)$, the whole loss is polynomial in $r$. The field separation matters, as Example 24.4 shows.

[Section 26](26-moving-progressions.tex) applies this to polynomial phases $P_i(z)$ on $z^b=1+E_h(t)$ with $E_0=t$, $E_j=\exp E_{j-1}$. Coefficients can now involve **the entire lower tower**. For fixed data, in each derivative stratum the common set agrees with a finite union of polynomial preimages of the integers up to $O(U_h(2r)^C)$ points. The reduction to constant targets precedes the application of Yao's theorem. Derivative strata matter even in the leading term, as Example 26.2 shows.

[Section 27](27-visible-divisors.tex) gives a uniform refinement, even for varying equations. After counting the exact residue classes from constant binomial factors, the remaining ordinary loss is $O(U_h(2r)^C\exp(\kappa X/b))$, where $X=E_{h-1}(r)$. The integer $\kappa$ uses the largest proper divisors of the visible support-difference degrees specified there, with zero for degree one. It is at most half the largest visible degree rounded down. The degree of the fastest test phase does not enter $\kappa$. Examples 27.4–5 exhibit sharpness, a failure of using only the maximum degree, and a jump in the proportion of lost points.

[Section 28](28-cosets.tex) bounds the number of constant torus cosets needed to account for all but $O(U_h(2r)^C)$ common points. This holds uniformly over the moving systems. One coset can nevertheless require arbitrarily many distinct progressions. Proposition 28.2 produces $2^N$ of them from two fixed phases and two varying constant binomials, and proves this many are necessary.

[Section 29](29-uniform-density.tex) gives a uniform ordinary count despite the unbounded periods. It compares the moving count with a bounded rational linear combination of counts for a **fixed finite list** of polynomial preimages of the integers. The additive remainder is smaller than every positive power of $\exp X$ on the cover or of $R$ in the plane. For tuples of codimension at least $c\ge2$ the directions have degrees at most $\lfloor m/c\rfloor$, where $m$ is the maximum phase degree. In the visible-degree estimate with $\kappa>0$ the ordinary residual bound improves to $O(\sqrt X\exp(\kappa X/b))$ on the cover and $O(R^\kappa)$ on the plane. These scales are attained.

### Integer labels near a meromorphic pole

The [companion](puiseux.pdf) has its own [TeX master](puiseux.tex) and continues the section numbering. [Section 30](30-finite-shapes.tex) proves a finiteness theorem for exponential differential equations. In a minimal vanishing system of codimension at least two whose differences span the character space, additive tuples of transcendence degree one with independent classes modulo constants come from a finite list modulo translation. Coefficients may vary in fixed finite-dimensional complex spaces.

[Section 31](31-puiseux-labels.tex) applies this at a pole. On a single power cover $x=y^E$, common zeros of moving systems of codimension at least two are given, up to $O_\epsilon(R^\epsilon)$ points per annulus, by $H(y)+\alpha\in\mathbb Z^r$ for boundedly many rational shifts of a **fixed finite list of meromorphic tuples**. Every point given by the list is an actual common zero. The $H_i$ may have arbitrary analytic tails subject to the proved algebraic relations among them. The list is existential.

[Sections 32](32-curve-shifts.tex) and [33](33-local-count.tex) turn those integer conditions into a uniform expansion for common zeros, including minimum, maximum or designated orders. If $m$ is the largest phase pole order and the codimension is at least $c\ge2$, each direction has order $\rho=p/q$ in lowest terms with $pc\le m$. It contributes powers $\rho-2j>0$ with coefficients given by squared absolute values of Taylor coefficients. The total error is $O_\epsilon(R^\epsilon)$ uniformly, including overlaps and arbitrary rational shifts. With fixed equations the count either has this bound itself or is asymptotic to a positive multiple of $R^\rho$.

[Section 34](34-local-divisors.tex) sharpens the pole estimate of Section 23 below. For support rank at least two use the largest proper divisor of any visible positive pole order of a support difference. For rank one use $\sigma(ed_g)/e$ at each unit root, where $e$ is its local ramification, $d_g$ is the visible order and $\sigma$ denotes the largest proper divisor with $\sigma(1)=0$. After the exact retained residues, the loss is $O(R^\kappa)$ if the maximum $\kappa$ is positive, and $O_\epsilon(R^\epsilon)$ otherwise. The test may involve arbitrarily fast fixed phases. Example 34.4 realizes the exponent $1/q$ for every prime $q$ at a simple visible pole on a finite proper cover. Example 34.5 gives infinitely many hits in the subpower case.

### The total count through bounded error

[Section 35](35-sector-count.tex) treats a fixed sum $\sum a_j(z)\exp P_j(z)$ at $z=1/x=\infty$ with meromorphic coefficients at infinity. After combining equal polynomial phases up to constants, let $U(r)$ be the angular mean of $\max_j \operatorname{Re} P_j(re^{i\theta})$. The number of zeros with orders in $AR<|z|<BR$ is

$$
BR\,U'(BR)-AR\,U'(AR)+O(1).
$$

All its positive powers come from the principal parts. In fixed sectors with boundary directions as specified there, the formula uses the imaginary jumps at the switches of the maximum. A small-scale Wronskian bound and uniform finiteness for bounded angles control cancellation.

[Section 36](36-critical-strips.tex) specializes to $\sum H_b(z)\exp(bz^q)$ with lower phases of degree at most $q-p$. At each critical ray the count through radius $R$ is $|b_--b_+|R^q/(2\pi)+O(R^{q-p})$. The width in angle can be $C r^{-p}$ for $p<q$ and $C r^{-q}\log r$ for $p=q$. Example 36.2 gives sharpness tests.

### After excluding the prescribed set

[Section 37](37-good-count.tex) combines these results. A factor with positive visible order contributes good points unless every split root is a unit with every residue retained. If no factor contributes there are no good points sufficiently near the pole. Otherwise the highest order among contributing factors gives the leading power with a uniformly positive coefficient. Subtracting the simultaneous count from the total gives all positive powers through $O_\epsilon(R^\epsilon)$. The sector version supplies a count at each top critical ray of each contributing factor. A lower-order sector can lose all of its hits, even for an irreducible equation, as in Example 37.4.

### Faster phases in the exclusion

[Section 23](23-intrinsic.tex) removes the edge condition for all supports. Let $d>0$ be the maximum pole order of the differences $(\nu-\mu)\cdot u$ in $G$. The total zero multiplicity lost to nonsimple or excluded points equals the exact count from the retained binomial residue classes, plus $O_\epsilon(R^{d/2+\epsilon})$. This is uniform in coprime tests from any fixed finite-dimensional complex space of Laurent polynomials over $L$. Examples 23.6–7 show the half exponent is sharp up to $\epsilon$. The proof combines a relative differential argument on arcs with Pila's block theorem and an integer determinant for coordinates with different bounds.

When a Laurent equation misses the fastest pole, its zeros can all lie on a coprime test. [Sections 12](12-binomial.tex) and [22](22-resonant-edges.tex) give a criterion at the actual pole order of its phase differences. For factors with support of rank at least two, require the exponents above each exposed edge of the leading polygon to lie on an affine lattice line. The loss is then negligible even for resonant faster phases. Factors in one character require a separate residue-class test. For polynomial phases with coefficients in $\mathbb C(z)$, Proposition 22.4 and Corollary 22.5 use Yao's structure theorem to give a stronger estimate without the edge assumption.

## Where two equations work

On a curve the two equations $Z_1+Z_2=3$ and $Z_1+2Z_2=5$ force $(1,2)$. With phases $(e^t,\sqrt{2}e^t)$ they never meet because $|Z_2|=1$ whenever $Z_1=1$. Sections 3 and 19 give further failures and compatible pairs, including infinite intersections.

For the coupled theorem fix a positive scale $s$. Solve in $p$ complex variables $w$ with phases $i\sum_{j=1}^d s^{-j}P_j(w)+B(s,w)$. The holomorphic $P_j$ are real on the real slice, $P_d(w)=Aw$ has rank $p$, and every nonzero integral row is nonconstant on some $P_j$. For a prime moving torus variety $W$ of codimension $p$ over the indicated meromorphic field assume

$$
\operatorname{rank}(MA)+\dim W^M\ \ge\ \operatorname{rank}M
$$

for each full-row-rank integral $M$. Section 6 gives a selection of $(C+o(1))s^{-dp}$ distinct transverse intersections. Any fixed later proper algebraic test loses only $o(s^{-dp})$ of the same selection. Take $p=2$ for a pair. Sections 20–21 count **all** intersections in a more specific region.

## A strict sixfold

The system of Section 15 is free and strictly rotund, with four-dimensional additive image and two coupled moving equations on the residual torus. It has Zariski-dense transverse exponential points even though every paired unimodular change fails the growing toric-corner criterion tested there. Sections 9 and 15 specify the residual equations and prove the geometric exclusions.

In the region (21.1), the two pole sizes are comparable to $s^{-a},s^{-b}$ for positive integers $a\le b$, and the last four torus coordinates lie in a logarithmic ball of radius $\rho$ about $\mathbf 1$. The full count is

$$
s^{-D}\big(C_{a,b}(\rho)+O(s^{1/26})\big),\qquad
D=\max(a+b,2b-2a),\qquad C_{a,b}(\rho)\sim c_{a,b}\rho^2
$$

with explicit $c_{a,b}>0$ as $\rho\to0$. The error is uniform for $0<\rho\le \rho_0$. Each proper bounded-degree exclusion costs $O(s^{-D+1/26})$ uniformly in its coefficients. This still gives a positive asymptotic for $\rho=s^\alpha$ with $0<\alpha<1/52$. The result is density in the paired coordinates. Genericity of a single point over an assigned countable field and unrestricted EAC remain outside the conclusion.

## Proof map

| Pages | Statements and source |
|---|---|
| 2–11 | [Determinant and evaluation](01-determinant.tex), [pole and global counts](02-counts.tex), [field choices and counterexamples](03-fields-and-limits.tex) |
| 11–22 | [Successive specialization](04-successive.tex), [sampling](05-sampling.tex), [coupled theorem](06-contact.tex), [flat deformation](07-flat.tex), [lifting](08-lift.tex), [direct tests](08-examples.tex) |
| 22–32 | [Families of examples](09-application.tex), [nonlinear leading terms](10-nonlinear.tex), [rational cubic sixfold](11-rational.tex), [uniform estimates](11-uniform.tex) |
| 32–38 | [Slower binomial poles and resonance](12-binomial.tex), [visible edges with faster exclusions](13-edges.tex) |
| 38–48 | [Quantitative field estimates](14-quantitative.tex), [cyclic covers](14-double.tex), [parameter fields](14-parameters.tex), [strict sixfold and obstructions](15-corner-obstruction.tex) |
| 48–60 | [Arbitrary complex coefficients](16-propagation.tex), [tower criterion](17-towers.tex), [ordinary zero asymptotics](18-iterated.tex), [progressions using Yao's structural theorem](19-progressions.tex) |
| 60–65 | [Full count near a regular torus value](20-local-count.tex), [unequal pole rates on the strict sixfold](21-rates.tex) |
| 66–71 | [Resonant edges, the factorwise criterion and comparison with the polynomial case](22-resonant-edges.tex) |
| 71–80 | [The intrinsic pole bound for all supports and two sharpness examples](23-intrinsic.tex) |
| 80–84 | [Global tower estimates and a moving common target](24-tower-labels.tex) |
| 85–88 | [Constant targets, algebraic separation and a polynomial bound](25-constant-targets.tex) |
| 88–90 | [Progressions on cyclic covers with moving coefficients and a double-zero example](26-moving-progressions.tex) |
| 90–94 | [Proper divisors of the visible degrees and uniform counts for moving systems](27-visible-divisors.tex) |
| 94–97 | [Uniformly many torus cosets and a counterexample for progression lists](28-cosets.tex) |
| 97–100 | [Uniform density formula for arbitrary periods and sharp ordinary upper bounds](29-uniform-density.tex) |


## Reproduction

Run from this directory with Python 3.10 or later. The first command uses only the standard library. The other two use SymPy 1.14 (the version recorded in the [checks](checks.md)) and pdfLaTeX with the packages listed in the masters. Install the recorded Python dependency with `python3 -m pip install -r requirements.txt`. The exact historical Python patch version, transitive dependency versions, and TeX distribution were not recorded, so this is not a complete environment lock. The driver compiles both notes three times in a temporary directory with shell escape disabled. Add `--strict-layout` to require the released 100- and 24-page counts; otherwise a changed page count is reported without conflating a TeX layout difference with the finite mathematical checks.

~~~sh
python3 -B verify.py --hashes-only
python3 -B verify.py
python3 -B verify.py --full
~~~

The [driver](verify.py) checks [SHA-256 digests](SHA256SUMS), source references, [symbolic identities](symbolic_checks.py), [integer-label examples](label_checks.py), [certificates for 27 local solutions](certificate.py) and [winding numbers](circle_certificate.py). The full run includes all ten tower winding certificates and all seven [sector checks](sector_checks.py). The finite checks are independent of the written proofs. They do not certify the general theorems. Literature and dependency citations accompany the individual arguments. Neither manuscript is formalized in Lean.
