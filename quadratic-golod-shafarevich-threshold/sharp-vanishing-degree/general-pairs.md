# General paired evaluations in characteristic zero

This is a refinement of the sufficient criterion in [elliptic.md](elliptic.md). It changes the choice of paired points and the arithmetic test. In this note the base field is $\mathbb C$.

## Statement

Keep $E$ without complex multiplication and take $Z=\{(P_i,Q_i):1\le i\le r\}$ general in $E\times E$. Each coordinate projection has distinct images. For $1<x<r$ rational call $x$ admissible here if it lies in no interval
$$
       (p/q,u/v),\qquad p,q,u,v>0,\quad uq-pv=1,\qquad
                     r\mid p\ \text{or}\ r\mid u.                \tag{1}
$$
Use this definition throughout this file and include $x=1$ by convention. For $x=a/b$ reduced put $g(x)=\gcd(a,r)$.

**Interpolation.** For each admissible $x>1$, with $r/x=c/d$ reduced, the map
$$
 H^0(F)\otimes H^0(B)\longrightarrow
            \bigoplus_i F_{P_i}\otimes B_{Q_i}                  \tag{2}
$$
is an isomorphism for general stable bundles of slopes $x,r/x$ and ranks $b,d$. One choice of $Z$ works for any prescribed finite list of such slopes. If $g(x)\in\{1,r\}$, the exceptional locus in the two determinant parameters is a union of finitely many coordinate fibers.

**Vanishing.** Suppose $n\ge4$, $r=\lfloor n^2/4\rfloor+1$, $f(x)=n-r/x$, and there are admissible rationals
$$
         r>x_1>x_2>\cdots>x_s\ge1,\qquad x_1\ge n,\quad
         x_{i+1}\ge f(x_i),\quad f(x_s)\le0.                   \tag{3}
$$
Suppose there are no three consecutive terms with $1<g(x_j)<r$ linked by two equalities $x_{j+1}=f(x_j)$. Then $\nu_{\mathbb C}(n)\le s+1$. Use exactly the relation space
$$
 V=H^0(E,L)^*,\qquad R=\left\langle
       \operatorname{ev}_{P_i}\otimes\operatorname{ev}_{Q_i-v}:1\le i\le r
                      \right\rangle ,                          \tag{4}
$$
where the degree-$n$ line bundle $L$ and point $v$ are general after fixing $Z$. Thus (3) certifies the required surjectivity in a specified family. The [integer specialization](integer-witness.md) is also available whenever this bound is proved.

## Proof of interpolation

We use the product equivalence $\Phi:D^b(X)\to D^b(Y)$ and notation in [interpolation.md](interpolation.md), with $X=E^2$, $Y$ the product of determinant parameter curves, $\mu=x,\nu=r/x$, $g=g(x)$ and $e=r/g$. In particular $N=ac=rbd$, $d=a/g$, $c=eb$. The square complex $\Phi(I_Z)=[V'\to W']$ in degrees $0,1$ has fibers (2). Its difference of first Chern classes $c_1(W')-c_1(V')$ is $\operatorname{diag}(e,g)$. The descriptions of the two bundles and their restrictions there apply to arbitrary distinct pairs.

The extra input is the first assertion of [Yoshioka, Theorem 2.1](https://arxiv.org/pdf/math/0605190#page=3). It applies to a transform by a universal family of stable semihomogeneous sheaves on an abelian surface. The Picard-rank-one condition in the ensuing birationality assertion is unnecessary for the assertion used here. See also [Coskun, Nuer and Yoshioka, §2](https://arxiv.org/pdf/2408.06095#page=4) for the moduli and semihomogeneous facts below.

To check the orientation of this hypothesis, regard the product kernel as a family on $Y$ parametrized by $X$. Its members are the images of skyscrapers. They are exterior products of stable elliptic bundles, hence semihomogeneous by the determinant classification on each curve. They are simple by the equivalence, hence stable by the simple semihomogeneous bundle theorem. Their Mukai vector is primitive and isotropic, also by the equivalence. The corresponding moduli space is a smooth irreducible surface by [Coskun, Nuer and Yoshioka, Theorem 2.1(2)](https://arxiv.org/pdf/2408.06095#page=4). The classifying map from $X$ is injective on geometric points, again by the equivalence. Being proper and quasi-finite it is finite, and it is surjective by dimension. In characteristic zero this gives a finite birational map to a smooth surface, hence an isomorphism. So the kernel is indeed universal in the required direction.

Apply Yoshioka's assertion to the primitive vector $w=(1,0,-r)$ of square $2r$ on $X$. The moduli in question consist of $I_{Z'}\otimes M$ with $Z'$ a length-$r$ subscheme and $M\in\operatorname{Pic}^0(X)$, by taking double duals. They are irreducible by the same moduli theorem, and reduced distinct-point configurations form a nonempty open subset. Twisting by $M$ simply translates the two parameter curves up to a common tensor twist, by the exterior product description. If any member transforms to a sheaf up to shift, its complex is generically acyclic since its numerical rank is zero. This is an open condition at a point of $Y$ where the square matrix is invertible, also in the family of length-$r$ subschemes. Indeed the source has no higher cohomology by positive slopes, and restriction to a finite flat family gives a vector bundle for the target. This would prove generic success of (2).

Otherwise, for general $Z$, let $K$ and $J$ be the kernel and cokernel of the matrix of sheaves. Each has the same positive rank. Yoshioka's theorem identifies these two cohomology sheaves as semihomogeneous, with vectors $\ell_0 w_0,\ell_1 w_1$ for isotropic integral vectors satisfying
$$
      \langle w_0,w_1\rangle=-1,\qquad
                 (\ell_0-1)(\ell_1-1)=0.
$$
Taking the square of their difference gives $\ell_0\ell_1=r$. In particular one of their vectors is divisible by $r$ in the integral Mukai lattice. Applying $\Phi^{-1}$, the two vectors still differ by $w$. Thus
$$
       \operatorname{ch}(\Phi^{-1}K)=(h,-rH,rm),\qquad
         h\equiv0\ \text{or}\ 1\bmod r,                         \tag{5}
$$
with $H$ an integral symmetric matrix and $m$ an integer. Moreover this vector is isotropic.

At this point the entire argument under **The numerical obstruction** in [interpolation.md](interpolation.md) applies. Its only inputs were isotropy, integrality and divisibility as in (5), the subobject and quotient maps, and semistability of $V',W'$ on general translates of elliptic directions. It gives positive integers with
$$
        p/q<x<u/v,\qquad uq-pv=1,\qquad
                       h=uq,\quad h-1=pv,\quad r\mid pu .
$$
The extra congruence in (5) implies $r\mid u$ or $r\mid p$, since $\gcd(p,q)=\gcd(u,v)=1$. This contradicts (1).

The nonzero determinant section thus obtained is a section of an exterior product of line bundles of degrees $(e,g)$, since its class has zero mixed coefficient. When $g=1$ or $e=1$ one of the two spaces of sections is one-dimensional. Every section then factors, proving the claim on exceptional sets. Finitely many conditions on general $Z$ can be met simultaneously by irreducibility.

## Proof of vanishing

The sheaf recursion and the control of a single step in [elliptic.md](elliptic.md) apply verbatim with $iP,iQ$ replaced by $P_i,Q_i$ and the interpolation just proved. In particular strict inputs give only constant output classes at the upper bound before twisting. An equality input at $x_i$ can give nonconstant classes before twisting only if $1<g(x_i)<r$. If $x_1>n$, the first input is strict.

We check carefully the possible two successive steps with nonconstant outputs. Use the geometric generic point $(w,v)$ of the two parameters of $L,v$ as in that proof. Write
$$
 \lambda_0=0,\qquad \lambda_j=-r/x_j,\qquad
                   T_j=w-\lambda_j v .
$$
Use determinant parameters divided by rank, with origins chosen up to constants. Rational multiples are interpreted up to torsion, which is constant. Any two distinct $T_j$ are algebraically independent because the $\lambda_j$ are distinct.

Trace a stable class at equality along the filtration argument of that proof. Starting at $F_1=L$ or immediately after any constant output before twisting, its normalized parameter at step $i$ is $T_{i-1}$ plus a constant. If it gives a nonconstant output $Y_i$ before twisting, then $Y_i$ is algebraic over $T_{i-1}$ by the determinant divisor. After twisting, $Y_i+T_i$ is nonconstant. This already handles an isolated such step.

Suppose another nonconstant output can follow immediately. Then $x_{i+1}=f(x_i)$, and also $\lambda_{i-1}=x_i-n$ because the input at $i$ was at equality. We claim that $Y_i+T_i$ and $T_{i+1}$ are algebraically independent. Indeed
$$
 T_i=\beta T_{i-1}+(1-\beta)T_{i+1},\qquad
 \beta=\frac{\lambda_i-\lambda_{i+1}}{\lambda_{i-1}-\lambda_{i+1}}
          =\frac{r}{nx_i}.
$$
If the claim failed, $Y_i+\beta T_{i-1}$ would be algebraic over each of two independent elliptic parameters, hence constant. This last implication follows from transcendence degree one of each function field and independence.

For $x_i=a/b$, put $g=\gcd(a,r)$, $e=r/g$, $d=a/g$. In the actual determinant coordinates the correspondence of (2) would therefore contain a translate of the elliptic subgroup parametrized by
$$
                (bT_{i-1},\,d\beta T_{i-1}).
$$
The sign in the second coordinate uses the dual bundle $B^\vee$ as the output. The ratio $d\beta/b=e/n$ has reduced denominator $n/\gcd(e,n)$. Projection of this subgroup onto the first curve has degree $(n/\gcd(e,n))^2$, by parametrizing with coprime integer multipliers. But the degree of the entire divisor on a general fiber of that projection is $g$. This is impossible since
$$
       \frac{\gcd(e,n)^2}{e}\le\gcd(e,n)\le\gcd(r,n)\le3
                   <\frac{n^2}{r}.
$$
Here $n\ge4$ and $4r-n^2\in\{3,4\}$, with $r=(n/2)^2+1$ when $n$ is even.

This proves independence. The second output before twisting is algebraic over $Y_i+T_i$, so adding $T_{i+1}$ cannot give a constant. By the hypothesis on triples, a further consecutive nonconstant output is impossible. Strict inequalities in (3) leave no input class at equality, and a constant output before twisting restarts the argument. Thus every equality class after twisting is nonconstant. The final step of [elliptic.md](elliptic.md) now gives $H^0(F_{s+1})=0$, as claimed.
