# The rounded degree is also a lower bound for common elliptic embeddings

Use the **general-pair** definition of admissibility in [general-pairs.md](general-pairs.md). For a positive rational $y\le n$ write $U(y)$ for the least admissible rational at least $y$, with $U(y)=1$ if $y\le1$. This is computed by [general-slopes.py](general-slopes.py). Form the following sequence with $r=\lfloor n^2/4\rfloor+1$ and $n\ge4$.
$$
            y_1=n,\qquad x_i=U(y_i),\qquad y_{i+1}=n-r/x_i .
$$
Stop the first time $y_{s+1}\le0$ and put $D_E=s+1$. The construction terminates. For example the argument of [constant-gap.md](constant-gap.md) gives termination for large $n$, and directly for fixed $n$ the non-full widths in phase have supremum strictly less than one since their integer $j$ is positive. There are finitely many full intervals and each can be used at most once. No perturbations are used in defining $D_E$.

**Theorem.** Every presentation by $r$ tensors from point pairs on a single elliptic embedding by a line bundle of degree $n$ has first vanishing degree at least $D_E$. Whenever the check on consecutive gcds in [general-pairs.md](general-pairs.md) succeeds for this sequence, this is the **exact optimum within that family**, in each characteristic over a sufficiently large algebraically closed field.

## Proof

Take a general set of pairs on the ordinary curve with endomorphism ring $\mathbb Z$ used in [general-characteristics.md](general-characteristics.md). We may apply [interval-resolution.md](interval-resolution.md) simultaneously to the finitely many maximal intervals actually used by the sequence. We may also assume that the two coordinate projections are disjoint and each is injective. Use the bundle recursion of [elliptic.md](elliptic.md), with the translation absorbed into the point pairs. Thus $F_1=L$, $F_{i+1}=L\otimes G(F_i)$ and $A_i^*=H^0(E,F_i)$.

We show by induction $\mu_{\max}F_i\ge y_i$ whenever $y_i>0$. Let $H$ be the top semistable piece of $F_i$, of slope $x\ge y_i$. Then $G(H)\subset G(F_i)$.

* If $x\ge x_i$, the rank of $G(H)$ is $h^0(H)=x\operatorname{rk}H$, and its degree is at least $-r\operatorname{rk}H$ by its defining kernel. Hence its maximum slope is at least $-r/x_i$.
* If $x<x_i=1$, it contains $H^0(H)\otimes\mathcal O_E(-\sum Q_i)$ with the sum over the second coordinates of the configuration. This gives the same bound since $h^0(H)>0$.
* In the remaining case $y_i$ lies strictly inside a maximal forbidden interval $(p/q,u/v)$ with $x_i=u/v$. We have $p/q<x<u/v$, so (2) in [interval-resolution.md](interval-resolution.md) gives $\mu_{\max}G(H)=-r/x_i$.

Tensoring by $L$ proves the induction. In particular $F_s$ has a subbundle of positive slope, so it has a nonzero section by Riemann–Roch and $A_s\ne0$. Nonvanishing persists under specialization since it is the failure of a full-row-rank condition. Thus the bound holds for all pairs and all degree-$n$ line bundles on this curve.

One may use the geometric generic elliptic curve in each characteristic in this proof. For instance the Tate curve used there has transcendental $j$ over the prime field, since its Laurent series begins with the inverse of the parameter. In characteristic zero one can also take a transcendental complex $j$. The specialization to arbitrary smooth elliptic curves is through the irreducible family of nonsingular Weierstrass equations with marked points and a degree-$n$ line. Explicitly the base is the nonzero-discriminant open in the affine space of the five Weierstrass coefficients, and the marked points and line are obtained by taking copies of the universal smooth curve over it, using the origin to identify the Picard torsor. This family is irreducible by smoothness and geometric irreducibility of its fibers. Sections of the degree-$n$ line form a vector bundle by base change. Locally choose bases and fiber trivializations, so nonvanishing is indeed a closed rank condition there. This proves the lower bound in every characteristic. The matching assertion follows directly by applying the general-pair criterion and its characteristic-free version to the $x_i$.

## Example

For $n=84$, $r=1765$ and $D=131$, the simpler parity lower bound for common elliptic models is $131$. The command `python3 general-slopes.py 84` gives $D_E=133$, including the gcd check. Thus even though $D$ is odd, no configuration of this type can give $131$ in this case. This leaves arbitrary quadratic relations completely open at that degree.
