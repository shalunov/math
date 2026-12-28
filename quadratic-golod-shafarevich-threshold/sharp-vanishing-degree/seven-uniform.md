# An integral comparison in degree thirteen

For seven generators and thirteen relations the first vanishing degree is **at most thirteen over every infinite field**. This is one above the [lower bound](boundary.md).

Use [outer-blocks.md](outer-blocks.md) at length 13 with $j=4$, $h=6$, $k=1$, $p=4$, $q=3$. In lengths $1,\ldots,6$ the [ordinary spectra](endpoint-spectrum.md), omitting multiplicities, are
$$
  7,\quad 36/7,\quad \{22/5,9/2\},\quad \{4,37/9\},\quad
       \{15/4,4\},\quad \{53/15,15/4\}.
$$
Take the admissible $x=23/5$, $y=10/3$. On the path to $23/5$ from $(4,5)$ the successive mediants are $9/2,14/3,23/5$. None of the earlier endpoints has numerator divisible by 13. On the other path all numerators are below 13. Thus $x>9/2$, $f(x)=96/23\in(4,13/3)$, $f(y)=31/10\in(3,13/4)$ and
$$
              53/15<\sigma=11/3<15/4,\qquad 11/3<26/7 .
$$
By [free-middle.md](free-middle.md) this leaves just the two-site comparison on each outer block. It is enough to certify one orientation for general data, by reversal and intersection of open conditions. The dimensions in the notation of the outer proof are $(A,B)=(4,11)$ and $(A',B')=(1,6)$.

## Small matrices over the integers

Use [integral-cyclic.md](integral-cyclic.md) and the uniform collision of [integral-graphs.md](integral-graphs.md), with
$$
 X^{13}=1,\quad Y=X^4,\qquad u^{13}=1,\quad v=-u^3.
$$
Take $L$ of gluing 1. In local order let $(P,Q,a,c,s)$ be $(4,3,23,5,1)$ or $(3,4,10,3,-1)$, where the letter $s$ denotes orientation. Let $(z,w,g)$ equal $(X,Y,u)$ or $(Y,X,v)$ respectively. Thus $z=w^{-sQ}$ at the marks and $g^{13}=(-1)^P$. The coordinate $z$ is on the input and $w$ on the output. The input bundle has splitting degrees
$$
       (4,5,4,5,5)\quad\text{or}\quad (4,3,3)
$$
in order. Its section matrix $C(z)$ uses the constant coefficients in the $c$ components followed by their free interior coefficients. Each top coefficient is the previous component's constant, cyclically, with a factor $h$ for component zero. Use $h=1$ on the first side and the limit $h=0$ on the second. This last specialization is taken only in the polynomials representing inputs. Arbitrary nonzero $h$ makes the input honest, and both input evaluations are surjective by the interior columns. The ranks below persist on moving off zero. The smoothing and density argument at the end of [eight.md](eight.md) applies to both coprime numerical types.

Write $F$ for the modified bundle on either side and $U$ for the upper comparison bundle of rank $Q$, gluing $C_{(-1)^Q}$ in the convention of [fourteen.md](fourteen.md). The following are the two linear systems per side in [seven_uniform.py](seven_uniform.py).

* For $\operatorname{Hom}(F,U)$ take a matrix numerator $D(w)$ over $1-w^{13}$ with $Q$ rows and $a$ columns. Row $j$ has degree at most $d_j=13-Q+[j=0]$. Modulo $w^{13}-1$ write
$$
                       D(w)=R(w) C(w^{-sQ})
$$
where $R$ has size $Q$ by $c$, with entries of degree below 13. Indeed on the quotient defining the modification this is exactly the condition on polar parts, as is seen by splitting off the imposed quotient locally. Each $d_j<13$, so this reduction determines $D$ uniquely. Impose the vanishing of the coefficients above $d_j$ in each row and impose $D_{j,d_j}=-(C_{(-1)^Q} D(0))_j$ at the node. The sign comes from the leading coefficient of the denominator. These are the systems **res**.
* For the line comparison take an $a$-vector polynomial $f(w)$ over the label algebra of degree at most $Q$, with top coefficient $g^{-1} f(0)$. Impose $C(w^{-sQ})f(w)=0$ modulo $w^{13}-1$. Expand in the basis $1,g,\ldots,g^{12}$. These are the systems **evaluate**.

The first systems have full row minors of order 184 and 150, with determinant $-1$ in both cases. The second have such minors of order 845 and 507, again with determinant $-1$. Hence the Hom dimensions are 11 and 6. In the second systems surjectivity of the expanded map is surjectivity over the label algebra. The kernel is locally free of rank 4 or 1 there. In particular the cohomological dimensions are the expected ones also at nonreduced labels, by the split surjections and Riemann–Roch. The unit minors permit lifting through the formal mark construction. The verifier uses the first independent columns and primitive integral null vectors obtained by clearing the free-column solutions. It checks the original equations on these vectors.

## The final minors

The ordinary composition scalar $N$ is the zeroth entry of $D(0)f(0)$, since the upper column has initial entry 1 at zero. For clarity the section in global coordinates is
$$
 S(X,Y)=\left(1+u X^4+\sum_{i=1}^3 u^{-3i}X^i\right)(1+vY^3)
                +(1+uX^4)\sum_{i=1}^2(-u)^iY^i .
$$
The upper columns are $a=(1-u^{-3}X,u^{-1},u^{-2})^t$ and $b=(1+uY,v^{-1},v^{-2},v^{-3})^t$. Use $\kappa$ of (6) in [integral-cyclic.md](integral-cyclic.md). For a common $7$ by $7$ integer matrix $T$ in the basis $1+t^7,t,\ldots,t^6$ set
$$
\begin{aligned}
 M_L&=[1]_X(\kappa b)^t D_L(X)
                \operatorname{ev}_X T\big(S(-,Y) f_L(-)\big),\\
 M_R&=[1]_X(\kappa^t a)^t D_R(Y)
                \operatorname{ev}_Y T\big(S(X,-) f_R(-)\big).
\end{aligned}
$$
Here $[1]_X$ takes the constant after power reduction, and $T$ acts componentwise in section coordinates, ignoring the determined seventh coefficient on input. The matrices **omega** and **matrices** implement these Laurent polynomials by their terms. By the derivative calculation of [nodal-resolution.md](nodal-resolution.md), after uniform collision we use
$$
                 [1]_u\big(M_L N_R + N_L M_R\big).                \tag{1}
$$
Indeed before collision the signs are opposite, and multiplying by $1-\rho^{13}$ changes the first pole by the factor $-\rho^{13}$ and the second by 1. The common minus sign can be dropped.

Take the 52 left null vectors of the section system paired with the first right vector. For each such pair use (1) against the first 52 of the 66 Hom pairs in lexicographic order. This is a legitimate subtest even without any assertion about generators over the label algebra. After lifting the vectors, coefficient extraction at the reduced general labels is a linear combination of ordinary evaluations, so the resulting rows or columns are combinations of the true derivative test. The dimension to be certified is exactly $13\cdot4\cdot1=52$ by the resolution and the cohomological dimensions. The code uses the transpose of the resulting square matrix.

For the three literal perturbations in the verifier the order-52 determinants have successive common divisors
$$
      85478149536915785034451804527854782821817697678706951988278,
                         \qquad 662,\qquad 1 .
$$
Run **python3 seven_uniform.py** with python-flint (tested with 0.9.0). The transcript gives each determinant. Thus in every characteristic at least one test has full rank. The uniform collision, lifting and smoothing arguments cited above give the required injective comparison on general smooth data. The outer construction and openness now prove the assertion. This method supplies geometric witnesses and does not require a rational choice of all the auxiliary data over any specified finite field.
