# Independent checks and certificates

## The moving sixfolds

Run `python3 certificate.py` with Python 3.10 or later. The script uses only integer arithmetic in the standard library and checks its inequalities even under `python3 -O`. It certifies one point in Section 9 and two separate sets of 13 affinely independent points, one in Section 11 and one in Section 15. It uses no probabilistic or floating point step. The proof of the asymptotic statements in the note does not depend on the code.

### The three systems

First take the moving sixfold in Section 9 of [the note](09-application.tex), with the *positive* sixteenth root of 2. Use $v=(v_1,v_2)$ as local variables, and set

$$
 y_j=(v_j+1/2)/(v_j-1/2),\quad x_j=\log y_j,\quad
 u_i=\alpha^{i-1}(v_1^3+x_1^4)
 +\alpha^{4(i-1)}(v_2^3+x_2^4)
 +\delta_{i3}v_1+\delta_{i4}v_2,\qquad Z_i=e^{u_i}.
$$

Here the logarithms are given by the series near $y_j=1$. Define

$$
F(v)=
 \begin{pmatrix}-1&-2&1&0\\-2&-5&0&1\end{pmatrix} Z+
 \binom{2}{6}-
 \binom{(y_1-1)Z_1Z_2}{(y_2-1)Z_1^2 Z_2}.
$$

The exact complex center $v^0$ has numerator pairs in `CENTERS` and common denominator $10^{110}$. For orientation, it is approximately

$$
(-0.000592485+35.998949106 i,\quad 0.000607771+35.000685024 i).
$$

For the [rational sixfold in Section 11](11-rational.tex) use exactly the same $x,y,Z,F$ with

$$
u=(v_1^3+x_2^4,\ v_1^2v_2+v_2+x_1^4,\ v_1v_2^2+v_1+x_2^4,\ v_2^3+2x_1^4).
$$

The 13 exact centers in [rational-centers.json](rational-centers.json) have the same common denominator $10^{110}$ and are stored as signed integer strings for the real and imaginary parts of each coordinate. The first center is approximately

$$
  (-0.000124702+44.99981549 i,\quad 0.000206392+47.00049170 i).
$$

For the [system of Section 15](15-corner-obstruction.tex), use $A,B,D_0$ from that section and

$$
     f=x_1^2+x_2^2,\quad g=fv+D_0 x^{[5]},\quad u=Av+Bg .
$$

The 13 centers in [corner-centers.json](corner-centers.json) use the same format. The first is approximately

$$
  (-0.0080460053+63426.56443 i,\quad 0.0045328819+109681.47144 i).
$$

For **each** center and its indicated system, in the *closed* complex polydisc $\max_j |v_j-v^0_j|\le 10^{-90}$, $F$ has precisely one zero. The Jacobian there is invertible. On that polydisc

$$
 (Z_1-1)(Z_2-1)(Z_1-Z_2)(u_1+u_2)\ne 0,\quad
 |x_j|<0.03,\quad |\operatorname{Im}u_i|>75000.
$$

Since $x'_j=-1/(v_j^2-1/4)$, the chart has full rank and the graph meets the sixfold transversely as in Sections 9, 11 and 15. In Section 15 the checker also verifies $|x_j|<1/20000$.

Each of the two sets of 13 paired points has an invertible evaluation matrix with rows

$$
 (1,x_1,x_2,u_1,u_2,u_3,u_4,y_1,y_2,Z_1,Z_2,Z_3,Z_4).
$$

Thus the points in each set are distinct and no affine hyperplane of the 12-dimensional ambient coordinate space contains that set.

### How the inequalities are proved

`Ball(a,b,r)` encloses all complex numbers at distance at most $r/S$ from $(a+ib)/S$ in the norm $|z|_1=|\Re z|+|\Im z|$, with $S=10^{180}$. This norm is submultiplicative and dominates ordinary complex modulus. Integer floors in multiplication and integer division cost at most two units of $1/S$ in this norm. For the product with centers $c,d$ and radii $r,t$ in ordinary units, the uncertainty before rounding is at most $|c|_1 t+r(|d|_1+t)$. For a reciprocal, a rational trial value $q$ is verified by $\delta\ge|1-qz|_1$ and $\delta<1$. Then $|1/z-q|_1\le |q|_1\delta/(1-\delta)$ by the geometric series. The positive root $\alpha$ is enclosed by checking consecutive integer powers against $2 S^{16}$.

For Section 15, the integer part of $\theta S$ is obtained by taking the integer square root of $2 S^2+\lfloor\sqrt{2 S^4}\rfloor$. Taking the inner floor preserves the outer floor, since the squares used to test it are integers. The code evaluates $\theta'=\theta^3-3\theta$ in ball arithmetic and brackets the fifth root by consecutive integer powers. The derivative used for $g$ is

$$
     \frac{\partial g_k}{\partial v_j}
      =\delta_{kj}f+
        \big(2x_j v_k+5(D_0)_{kj}x_j^4\big)x'_j.
$$

For $b=1/(2v)$, the code checks $|b|_1\le 1/4$ and encloses $2\sum_{j=0}^{159}b^{2j+1}/(2j+1)$ with tail at most $3\cdot 4^{-321}$. For each exponential it first divides by $2^k$ to reach norm at most $1/4$. The degree 110 exponential polynomial in Horner form has remainder bounded by $2\cdot 4^{-111}/111!$ there. Repeated squaring then encloses the full exponential. Every radius is rounded up. The Jacobian $J=DF$ is evaluated by the product and chain rules using the displayed derivative of $x$ and $y'=-(y-1)^2$.

### Why the certificate suffices

Take the fixed rational matrix $C$ computed by rounding a trial inverse of $J(v^0)$. Its accuracy as an inverse is not assumed. The code tests, with ordinary complex max norm on vectors and the corresponding row sum norm on matrices,

$$
 \|CF(v^0)\|_\infty <10^{-100},\qquad
 \sup_v \|I-CJ(v)\|_\infty<10^{-55}.
$$

For the second estimate it encloses the polydisc by componentwise 1-norm balls of twice its radius. The strict inequalities imply $CJ(v)$ is invertible throughout, hence so are $C$ and $J(v)$. The map $v\mapsto v-CF(v)$ has Lipschitz constant below $10^{-55}$ by integration along segments. The code also checks directly that the displacement bound plus this derivative bound times the radius is smaller than the radius. The contraction mapping theorem gives the claimed unique transverse zero. The remaining inequalities are interval exclusions on the same entire polydisc.

### Certifying affine independence

Each row is enclosed on the entire corresponding polydisc. At each stage of complex Gaussian elimination the code chooses one fixed pivot row using the interval lower bounds, then verifies that the pivot ball excludes zero and certifies its reciprocal. The trailing entries are updated with the product and subtraction bounds. For every choice of entries from the original balls, the exact elimination follows the same row permutations with nonzero pivots. This proves nonsingularity without estimating a small determinant from rounded data.

The centers were found by numerical root searches. Those searches are not used as evidence. The input integers and the standard-library checker are sufficient to reproduce the verification.

## Ordinary zero counts on a double cover

Run `python3 -B circle_certificate.py` for radii 1 to 3, or `python3 -B circle_certificate.py 1 2 3 4 5` for the longer check. Both use [the integer ball arithmetic](certificate.py). The full check took about two and a half minutes in the working environment.

These are the results for $z^2=1+e^t$ and $f(z)=1+e^z+e^{z^3}$. The middle column is a comparison with the principal term in [Corollary 14.4](14-double.tex). Its rounded values are informational, and are not used in any decision.

| Base radius $r$ | Certified number over $\lvert t\rvert<r$ | $3r I_0'(3r/2)/\pi$, approximately | Boundary arcs |
|---:|---:|---:|---:|
| 1 | 0 | 0.9374 | 144 |
| 2 | 8 | 7.5504 | 692 |
| 3 | 44 | 44.0869 | 3,324 |
| 4 | 236 | 234.3089 | 17,452 |
| 5 | 1,196 | 1,191.6776 | 77,194 |

The argument principle counts **with orders**. Lemma 14.3 proves that here all these roots are simple. No root has $z=0$, so none is ramified. The final paragraph of the cyclic-cover proof excludes $(Z_1-1)(Z_2-1)(Z_1-Z_2)=0$ at every one of them.

### Additional heights

For [Section 18](18-iterated.tex), replace $e^t$ on the right of the cover equation by the $h$-fold exponential $E_h(t)$. The same integer checker applies one enclosed exponential at a time. All radii below are exact rational numbers. Run `python3 -B circle_certificate.py --height 2 1 5/4 3/2` and `python3 -B circle_certificate.py --height 3 1/4 1/2`.

| Height $h$ | Radius | Certified count | Boundary arcs |
|---:|---:|---:|---:|
| 2 | 1 | 12 | 2,160 |
| 2 | $5/4$ | 74 | 6,952 |
| 2 | $3/2$ | 384 | 34,800 |
| 3 | $1/4$ | 0 | 5,904 |
| 3 | $1/2$ | 936 | 88,900 |

The height-two series took about a minute and a half and the height-three series just under four minutes. These are tests of actual finite discs. No error constant for the asymptotic theorem is inferred from them. At all heights $z=0$ is the only possible ramification locus since $E_h'$ never vanishes. The same simplicity and exclusion checks as for height one apply.

### Proof of the winding calculation

For $z^2=1+E_h(t)$ the norm $F(t)=f(z) f(-z)$ is entire because the product is even. Its order at a base value is the sum of the orders upstairs, by the local norm calculation in Section 2. The checker encloses the image of the base circle under $F$, avoiding zero throughout.

For each of the first two quadrants the circle is parametrized by

$$
     t(v)=r\,i^j(1+iv)/(1-iv),\qquad 0\le v\le1,\qquad j=0,1 .
$$

The derivative has complex 1-norm at most $2\sqrt2\,r<4r$. The program uses the midpoint of each interval of length $1/n$ with radius $2r/n$ plus rounding. Conjugation and reversal give the other two quadrants. A proposed image ball meeting zero, or any excessively wide input enclosure, causes subdivision. The test raises an error if it cannot certify the boundary.

The exponential is enclosed by computing its value at the ball center as before, with degree 28 and the corresponding factorial remainder. The extra error from the input radius $\delta<1$ in ordinary units is at most $|\exp(c)|_1\delta/(1-\delta)$ by the series. Repeat this step $h$ times to bound $E_h$. To take a local square root of $y=1+E_h(t)$, a trial $q$ is checked by bounding $|y/q^2-1|_1\le\delta<1/2$. The binomial series for exponent $1/2$ gives a root in the ball about $q$ of radius $|q|_1\delta/(2(1-\delta))$, since all nonconstant binomial coefficients have modulus at most $1/2$. Either sign works for the product $f(z) f(-z)$. No global choice of a square root on the base circle is needed.

Consecutive image balls meet at the true image of their common endpoint. Each ball is convex and misses zero, so the image arc can first be replaced by the two segments through its ball center. A segment between two successive centers lies in the union of their balls, by the triangle inequality and their nonempty intersection. This union is star-shaped about the true common endpoint. We may therefore replace the broken segment through that endpoint by the direct segment between centers, without changing winding. The code verifies intersection for every adjacent pair including the cyclic one and computes the winding of the resulting polygon with exact integer orientation tests. The usual half-open crossing convention counts a vertex on the ray just once.

## Symbolic checks

Run `python3 symbolic_checks.py` with SymPy 1.14. These finite checks are separate from the interval certificates.

* For $2\le n\le6$ and $3\le q\le8$, the omitted monomial count for the coordinate binomial ideals agrees with the formula in Section 1. The script checks the rectangular union bound for 3,216 degree choices.
* For $u=(t^2,\sqrt2\,t^2)$ use the five nonconstant monomials of degree at most two minus one, all in $(Z_1-1,Z_2-1)$. In $x=t^2$ the normalized Wronskian is a Vandermonde determinant minus the sum of the five determinants obtained by replacing one frequency by zero, each multiplied by the corresponding negative exponential. The checked order in $x$ is five. The change to $t$ adds ten from $(2t)^{10}$, giving order 20, at least $5\cdot 2$. The support norm is two. A separate two-variable determinant exhibits failure of the analogous common-order inference.
* The script checks the real-weight splitting of Section 8, residue examples in Section 12, and the distinct base-$m$ exponents for representative dimensions.
* For the applications it checks the number-field minor by polynomial gcd, the rational determinant 12, the line arrangement, both projective pole obstructions by unit Gröbner bases, and the chain rule used in the certificates. It verifies the Lipschitz and exceptional exponents $1/15$ and $1/30$ by exact rational arithmetic. For Section 15 it checks the cyclic quartic identities, the contact determinant, the two matrix calculations used to exclude rational directions, the additional derivative and the exponent $1/16$. These calculations do not substitute for the arguments over arbitrary rank or scale.
* A separate symbolic test factors a four-column derivative system term by term as in Section 16. It checks the linear exponent denominator $60$, the tower recurrence, and all twelve sixth-integer candidates modulo two in the final overlapping-progression example.
* For [the two-rate count](21-rates.tex) the code checks both contact determinants in the cyclic quartic, the Gram determinant $36$, the Jacobian of the faster chart and the exponent $1/26$. It tests the switch of the leading Jacobian term on $1\le a\le5$ and $a\le b\le5a$ by symbolic arithmetic on the displayed principal terms.

* The [resonant-edge calculation](22-resonant-edges.tex) takes $T=1/X$ and $T-k=X^d z$. For $2\le d\le6$ the coefficient of $X$ in $T^d-k^d$ is $dz$. For each of the six multiplicities $1\le\mu\le6$ the product of $d\tau z$ over the roots of $(\tau z)^\mu+t$ is $(-d)^\mu t$. The script checks these 30 resultant identities, a vanishing product for the forbidden one-character factor, and a cancellation in which collecting only some terms of a shared exponent would give an incorrect leading order.

## Integer labels and the Section 23 audit

Run `python3 -B label_checks.py` with the standard library. For integer first coordinates of magnitude at most $10^4$ it takes both exact square roots when possible in $a_2^2=a_1^{2h+1}$, with $h=1,2,4,11$, away from zero. The resulting pairs agree with $(n^2,n^{2h+1})$ for signed nonzero integers $|n|\le 100$. The same range of first coordinates gives the predicted parity in the last three cases for each sign of the target. The rational graph $(X^3+5)/(X-2)$ has the four predicted integral abscissas $2\pm1,2\pm13$ in the tested interval.

The [argument on blocks](23-intrinsic.tex) now specifies how to obtain a uniform finite order, locally extend the graph on a stratum by an implicit equation and count finite images with real parameters. It also explains why an infinite real-label incidence on an exceptional rational polynomial graph forces an entire congruence tail through any integral point there. The finite checks above only test examples. No step of the general argument is machine-certified.

## Checks on the tower statement

Two different uniformity tests are included in [Section 24](24-tower-labels.tex). Sending a common zero $a$ to zero makes $\log(r/|a|)$ arbitrarily large for fixed $r$. Moving a target beyond the maximum modulus gives zero hits with unchanged support mean. These require the two separate qualifications on varying equations.

In Example 24.4 one can divide both equations by $V=\exp t$. At $V=\tau k$ the derivative of the quotient with coefficient $c$ on the second exponential is $V(1+2ck)$. Restoring $V$ gives the two factors printed there, both nonzero for $k\ne0$ and $c=1,2$. The count follows from the proved single-progression formula, independent of the argument on definable graphs.

The integer-label script now tests the two derivative factors of Example 24.4 at 2,000 signed nonzero integers. It also checks the [restricted Pfaffian chart](25-constant-targets.tex) at 2,001 rational values $y=j/1000$ in $[-1,1]$. With $h=1/(1+y^2)$ the real and imaginary parts of $(1+iy)^4h^2$ satisfy the unit-circle identity and the sine and cosine derivative identities under $y'=(1+y^2)/4$, $h'=-yh/2$. These are exact rational computations with no numerical threshold.

For [Example 26.2](26-moving-progressions.tex) the script computes the coefficient of the squared displacement from $f=\tau k$ in the truncated ring through order two. It uses the exact identities obtained after imposing both constant exponential values equal to one. Only then does it specialize the formal nonzero parameter $\tau$ to four rational values, with 21 integers $k$ and three two-jets for $t$. The 252 expansions check the formula for the second derivative. They make no assertion that these rational specializations are periods of the complex exponential.

For [Section 27](27-visible-divisors.tex) the same script uses each $2\le d\le26$, the largest proper divisor $j$ and $p=d/j$. For $\ell=p+1,2p+1,3p+1$ it enumerates integral fibers of $y^p=x^\ell$ over $|x|\le120$ using exact integer roots and compares against $x=n^p$. This gives 75 pairs of degrees. It checks the odd-degree obstruction in that range and the three retained classes $0,4,2$ modulo six for the three targets in Example 27.5.

The script checks [Proposition 28.2](28-cosets.tex) for seven squarefree denominators, through the product of $3,5,7,11,13,17$. At every prime it enumerates the full fourth-power modulus and combines all survivors by the Chinese remainder theorem. For $B=3,5,15$ it also enumerates the full modulus $B^4$. The largest test has 64 residue classes. The proof that no shorter list of polynomial preimages works is separate from these checks.

The verification driver joins the wrapped lines in the pdfTeX build summary and compares the logged byte count with the file size. This handles line wrapping in the word “bytes” as the PDF grows.

For the [density lemma](29-uniform-density.tex) the script uses $\gamma(x)=(3x^2/2,x^4+x/2)$ and reference parameters $1/B$ with $1\le B\le9$. The degree-four coordinate has $A=2,c=2$, including the effect of a nonunit leading coefficient at the prime two. The full congruence enumeration modulo $2(2B)^4$ agrees on $[-5,5]$ with direct rational evaluation through denominator $4B$. For every integer interval tested in that range the discrepancy is at most the number of residue classes. The very-large-denominator argument and the uniform asymptotic use the written proof.

## Companion on integer labels

[Example 30.2](30-finite-shapes.tex) separates three hypotheses. In the first family implicit differentiation at $x=2$ gives $u'_N=1$ and $(Nu_N^2)''=2N$ there. In the second, adding the coordinate $x$ increases the transcendence degree while preserving independence. In the third, the two reduced monomials cancel separately, so the minimality hypothesis fails. The finite checks in the scripts do not replace any step of these differential arguments.

The companion has its own master and uses a commit pin to the 100-page manuscript. The same verification driver checks the two lists of inputs for disjointness, matches them to all TeX sources, checks internal references separately and compares freshly compiled PDF bytes.

For [Lemma 33.1](33-local-count.tex) the integer-label script checks 272 coefficients for $T=(y^{-1}+b)^D$, $1\le D\le32$. It expands the radial boundary value $(b\cos\theta+\sqrt{L^2-b^2\sin^2\theta})^D$ directly. For the coefficient of $b^{2j}L^{D-2j}$ it uses the exact circle moments of $\cos^{2a}\theta\sin^{2(j-a)}\theta$ and compares against the squared binomial coefficient in the formula. This includes nonzero terms below the leading one. The equality of the angular and discrete averages in these orders is proved in the lemma.

For [Examples 34.4–5](34-local-divisors.tex) the script solves the normalized implicit root equation through degree four over the rationals for five primes. It checks the leading nonconstant term of the unit-root exponent and separation of its rotations in 57 coprime pairs of exponents. It also checks the first 40 positive solutions generated by the indicated Pell unit. The passage to a global finite proper cover uses the splitting-field argument in the proof.

## Independent sector windings

[Example 35.5](35-sector-count.tex) uses $F(z)=1+e^{z^2}+z e^{z^2+z}$. The following counts include orders. They were calculated by [sector_checks.py](sector_checks.py) with the integer balls in [certificate.py](certificate.py) and the arc, exponential and polygon routines from [circle_certificate.py](circle_certificate.py). The direct command is `python3 -B -S sector_checks.py --full`.

| Radius | Right half | Left half | Full circle | Certified circular arcs |
|---:|---:|---:|---:|---:|
| 2 | 2 | 2 | 4 | 328 |
| 4 | 6 | 6 | 12 | 1,060 |
| 8 | 22 | 20 | 42 | 4,140 |
| 12 | 48 | 46 | 94 | 8,492 |
| 16 | 86 | 82 | 168 | 16,510 |
| 24 | 188 | 184 | 372 | 34,106 |
| 32 | 334 | 326 | 660 | 65,946 |

On each arc use the previously justified rational ball for $z$, then evaluate the two exponents separately. Subdivide until every image ball excludes zero. Real coefficients allow reflection. For the additional segment along the imaginary axis,

$$
\operatorname{Re}F(it)=1+e^{-t^2}(1-t\sin t)>0.
$$

Indeed $|t|e^{-t^2}<1$. At the endpoints with $r\ge2$, the complex 1-norm of $F(\pm ir)-1$ is at most $(1+2r)e^{-r^2}<1/2$, for instance by $e^{r^2}\ge1+r^2+r^4/2$. Within the right half-plane replace the image of the diameter by the path through $1$ in that ball of radius $1/2$. The same convexity argument as for the full circle allows adjoining its center to the polygon. Count each of the two resulting windings and also the original full winding, checking additivity. This computes zeros independently of the switch formula. It supplies no proof of an error estimate as $r$ tends to infinity.

For [Example 37.2](37-good-count.tex) direct substitution at $z=(2n+1)/2$ gives odd numerators over $4$ and $16$ for the two excluded integer tests. Every other zero of the product comes from $z^2$ integral and so has $z^4$ integral. In Example 37.4 the small perturbation vanishes at the center of every indicated disc, and the lower bound on the boundary makes the Rouché count exact. These test the distinction between the highest order of the product, the leading surviving order in the annulus, and what is visible in a single sector.
