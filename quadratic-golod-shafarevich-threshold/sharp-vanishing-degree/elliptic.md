# Vanishing from a rational sequence of slope bounds

Here is an explicit family of relation spaces and a sufficient test for its vanishing degree. It uses the [paired interpolation theorem](interpolation.md). The ground field in the construction is $\mathbb C$. By [the open-rank argument](boundary.md) a success proves generic attainment over every characteristic-zero field if the degree equals $D(n)$. For each successful $n$ the same then holds over infinite fields outside finitely many possibly exceptional positive characteristics.

## Criterion

Assume $n\ge4$, $r=\lfloor n^2/4\rfloor+1$ and write $f(x)=n-r/x$. Call $1$ admissible by convention. For $1<x<r$ rational, admissibility means that $x$ lies in no open interval
$$
          (p/q,u/v),\qquad p,q,u,v>0,\quad uq-pv=1,\quad r\mid pu.
$$
Call $x=a/b$ in lowest terms split if $\gcd(g,r/g)=1$ for $g=\gcd(a,r)$. In particular every rational is split for squarefree $r$.

**Theorem.** Suppose there are strictly decreasing admissible rationals
$$
 n=x_1>x_2>\cdots>x_s\ge1,\qquad
 x_{i+1}\ge f(x_i),\qquad f(x_s)\le0.                         \tag{1}
$$
Assume also that whenever $x_i,x_{i+1}$ are both nonsplit the inequality $x_{i+1}>f(x_i)$ is strict. Then $\nu_{\mathbb C}(n)\le s+1$.

The extra hypothesis is automatic if $r$ has at most one distinct repeated prime. Indeed for each prime $\ell$ with $\ell^2\mid r$ we have $\ell\nmid n$. For even $n=2m$ this follows from $r=m^2+1$ and $4\nmid r$. For odd $n$ use $4r=n^2+3$, noting that $3\mid n$ gives $v_3(r)=1$. If $\ell$ divides both $g$ and $r/g$, the reduced numerator of $f(a/b)$ is $n(a/g)-(r/g)b$ and is prime to $\ell$ since $\gcd(a/g,r/g)=1$. So two successive nonsplit terms at equality would require two different repeated primes.

## The relations

Use $E,P,Q$ as in the interpolation theorem. Pick a degree-$n$ line bundle $L$ on $E$ and a point $v\in E$, generally and independently. Put
$$
 V=H^0(E,L)^*,\qquad
 R=\left\langle \operatorname{ev}_{iP}\otimes
            \operatorname{ev}_{iQ-v}:i\bmod r\right\rangle .
                                                                    \tag{2}
$$
Evaluation here means any nonzero functional representing evaluation at the indicated point after a choice of fiber basis. These choices do not affect $R$. The two point sets are disjoint for general $v$. Independence of the $r$ tensors will follow from the vanishing, since $r-1$ relations never suffice for finiteness.

For a vector bundle $F$ put
$$
 G(F)=\ker\left(H^0(F)\otimes\mathcal O_E
        \longrightarrow\bigoplus_{i\bmod r} F_{iP}\otimes k_{iQ}\right),
$$
where $k_{iQ}$ denotes the skyscraper at $iQ$. Define $F_1=L$ and
$$
              F_{j+1}=L\otimes t_v^*G(F_j),\qquad t_v(z)=z+v.
                                                                    \tag{3}
$$
A zero bundle is allowed. We claim $H^0(F_j)=A_j^*$ inside $H^0(L)^{\otimes j}$. The claim starts with $j=1$. By (3), $F_j$ embeds in $H^0(F_{j-1})\otimes L$ for $j>1$, with equality away from $iQ-v$. Thus evaluation at every $iP$ in $F_j$ agrees with evaluation on the last tensor coordinate under the preceding identification. Taking sections in (3) imposes exactly the last adjacent pair of constraints from (2) on $A_j^*\otimes H^0(L)$. This proves the claim by induction. In particular the same $L,v$ must work at every step.

## Controlling a single step

For a bundle $F$ write $\mu_{\max}F$ for the largest Harder–Narasimhan slope, with value $-\infty$ for zero. By its factors at an upper bound $x$ we mean the stable Jordan–Hölder constituents of slope $x$ in that filtration, an empty list if $\mu_{\max}F<x$.

Let $x=a/b>1$ be admissible, $\nu=r/x=c/d$, and let $U$ be stable of rank $b$ and degree $a$. Then $G(U)$ has rank $a$ and degree $-rb$, by the individual surjectivity of evaluation for slope greater than one. For stable $B$ of slope $\nu$ we have
$$
 H^0(G(U)\otimes B)=\ker\left(
 H^0(U)\otimes H^0(B)\to\bigoplus_i U_{iP}\otimes B_{iQ}\right).
                                                                    \tag{4}
$$
By interpolation, for $U$ outside a fixed finite set the right side vanishes for general $B$. Therefore $G(U)$ is semistable of slope $-\nu$. Otherwise its largest slope piece tensored with $B$ would have positive Euler characteristic. Each stable constituent of $G(U)$ has the form $B^\vee$ for some $B$ where (4) is nonzero. Indeed on an elliptic curve extensions between distinct stable classes of the same slope vanish by Serre duality, so each such class occurs as a subbundle. The points $(U,B)$ of nonvanishing in (4) constitute the fixed determinant divisor of the interpolation theorem.

Thus for split $x$ the output classes are in a **fixed finite list**, independently of $U$ outside a fixed finite exceptional set. For arbitrary admissible $x$ and generic input class $U$, the output classes are algebraic over that input parameter, since the determinant divisor has a finite fiber there. At $x=1$ the split conclusion still holds. A generic degree-one line has a section nonzero at all $iP$, so $G(U)=\mathcal O_E(-\sum_i[iQ])$ up to isomorphism.

These bounds extend from stable inputs of slope $x$ to any bundle of maximum slope at most $x$ with no exceptional factors at $x$. Here are details for strict inequality and for filtrations.

1. Every bundle $H$ with $\mu_{\max}H<x$ embeds as a sheaf in a finite sum of stable $U$ of slope $x$, chosen in any prescribed nonempty open subset of their moduli curve. Take the common kernel $D$ of all maps to these $U$. Finitely many suffice, since successive strict decreases of a common kernel decrease rank, the quotients being torsion-free. Then $H/D$ embeds in a finite sum, so its largest slope is at most $x$. For general $U$ we have $\operatorname{Ext}^1(H/D,U)=0$ by Serre duality, excluding the finitely many slope-$x$ factors of $H/D$. If $D\ne0$, Riemann–Roch gives a nonzero map $D\to U$ since $\mu(D)<x$. This map lifts to $H$, a contradiction.
2. The functor $G$ is left exact on short exact sequences of bundles, by the kernel diagram and left exactness of sections. It also preserves sheaf injections of bundles even when the quotient has torsion, by the injection on global sections. The preceding embedding therefore bounds $\mu_{\max}G(H)$ by $-\nu$. Any factors at equality lie in the fixed list in the split case. In the nonsplit case with strict input one can use a fixed finite list as well, by embedding in sums chosen over the constant field if the input is varying. More explicitly, in the proof of step 1 allow all constant $U$ in the open subset over $\mathbb C$, taking all maps over the parameter-field extension. There are infinitely many distinct such $U$, so avoiding finitely many factors works unchanged. The resulting output classes at equality are constant. They can only come from horizontal components of the fixed divisor, since one may exclude any finite set of input classes.
3. Apply left exactness down a filtration with stable quotients. A subsheaf of a bundle with slopes bounded above by $-\nu$ has the same bound, and its constituents at equality occur among those of the ambient bundle. This follows by mapping the top semistable piece to the ambient top piece, and using that semistable bundles of fixed slope form an abelian category on a curve. Bounds and lists also propagate through extensions by the same argument or by intersecting a top piece with the subbundle.

## Simultaneous genericity

Work at the geometric generic point of $\operatorname{Pic}^n(E)\times E$ with coordinates $L,v$, over the constants $\mathbb C$. Denote by $w\in E$ the degree-zero parameter of $L$ after choosing an origin. For a stable bundle of rank $d$ and slope $\lambda$, its determinant parameter after tensoring by $L$ and pulling back the original bundle by $t_v$ changes by
$$
                        d(w-\lambda v)
$$
up to an additive constant. This follows from the translation formula for a line bundle of degree $d\lambda$. Rational linear combinations of points used below are understood after clearing denominators or passing to a finite isogeny. Two forms $w-\lambda v$ with distinct rational coefficients $\lambda$ are algebraically independent points of $E$ since their combined map is an isogeny after clearing denominators.

Set $\lambda_0=0$ and $\lambda_j=-r/x_j$ for $j\ge1$. We show inductively $\mu_{\max}F_j\le x_j$ and that every factor at equality has nonconstant determinant parameter, hence misses the finite exceptional set at the following evaluation. This is clear for $F_1$. If it holds at $j$, the single-step bound and (3) give $\mu_{\max}F_{j+1}\le n+\lambda_j=f(x_j)$. A strict slack in (1) gives an empty equality list. Otherwise every factor at equality is obtained from a stable constituent of $G(F_j)$ at $\lambda_j$.

* If that constituent is constant, in particular if $x_j$ is split, the new parameter is a nonzero integer multiple of $w-\lambda_j v$ up to a constant.
* A nonconstant constituent requires a nonsplit step and an input at equality, by the strict-input argument. If $j=1$ the input is parametrized by $w$. If $j>1$, the input at equality requires equality in the preceding bound in (1). By hypothesis $x_{j-1}$ is then split, so its output after twisting is parametrized by a nonzero multiple of $w-\lambda_{j-1}v$ up to a constant. Thus the constituent before the current twist is algebraic over $w-\lambda_{j-1}v$. Adding a nonzero multiple of the independent point $w-\lambda_j v$ cannot give a constant.

This proves the induction, including the final step with upper bound $f(x_s)$. If that bound is negative then $F_{s+1}$ has no sections. If it is zero, every slope-zero factor is a nonconstant degree-zero line, hence nontrivial, and there are again no sections. By the identification following (3), $A_{s+1}=0$. This is an open rank condition, so it holds on a nonempty open set of ordinary complex choices of $L,v$. The theorem follows.

## An example

For $n=10$ and $r=26$, a sequence satisfying (1) is
$$
 10,\quad 37/5,\quad 13/2,\quad 6,\quad 17/3,\quad 92/17,\quad
 26/5,\quad 5,\quad 24/5,\quad 55/12,\quad 13/3,\quad 4,\quad
 7/2,\quad 18/7.
$$
Here $f(18/7)=-1/9$ and $s+1=15=D(10)$. See [slopes.py](slopes.py) for exact arithmetic certificates of admissibility and further cases. The criterion proves an upper bound whenever the test succeeds. A larger bound or a failed test is inconclusive as to sharpness.
