# Removing the consecutive-gcd condition

Let $n\ge4$, $r=\lfloor n^2/4\rfloor+1$ and $f(x)=n-r/x$. Work in any characteristic. Admissible means outside the open positive Farey intervals $(p/q,u/v)$ with $uq-pv=1$ and $r\mid p$ or $r\mid u$, including $1$ by convention.

**Theorem.** The slope criterion (3) of [general-pairs.md](general-pairs.md) works with no condition on successive gcds. More precisely, suppose
$$
        r>x_1>\dots>x_s\ge1,\qquad x_1\ge n,\qquad
        x_{i+1}\ge f(x_i),\qquad f(x_s)\le0
$$
and all $x_i$ are admissible rationals. Then $r$ general pairs on a common general degree-$n$ elliptic embedding give vanishing in degree $s+1$. Consequently $D_E$ of [elliptic-exact.md](elliptic-exact.md) is the **exact minimum in that family for every $n$** over an algebraically closed field. It is an upper bound over every infinite field for the unrestricted minimum. This proves sharpness for the unrestricted problem whenever $D_E=D$, with $D$ from [boundary.md](boundary.md).

We use [determinant-curves.md](determinant-curves.md), including its argument for dominance by the trace pairing. In that argument the reduced smooth loci of the **fibers** are sufficient. Injectivity of the Kodaira–Spencer map is for the ambient family of sheaves, and hence for restrictions to smooth locally closed subvarieties. No smoothness of the map to the divisor space is required. Once smoothness and the stated ramification pattern of the curves are known, the monodromy survives isogenies on either base, including purely inseparable ones. These features matter in the application below.

## Two field observations

Let $k$ be an algebraically closed constant field over which the finite list of determinant curves has the stated properties. Let $F=k(E^2)$ with independent elliptic variables $w,v$. A form is a point $aw+bv$ for integers $a,b$ not both zero, and two forms are independent if their coefficient rows are independent over $\mathbb Q$. Constants added to forms do not affect the argument.

1. Suppose a projection of a determinant curve of degree $d$ has full symmetric monodromy as in [determinant-curves.md](determinant-curves.md). Take its fiber above $\xi+C$ where $\xi$ is a form and $C$ is algebraic over $k(\eta)$ for a form $\eta$ independent of $\xi$. Over $F$ augmented by $C$ and any other entries algebraic over $k(\eta)$, the geometric points of this fiber are still permuted by $S_d$. Indeed change variables by a unimodular integer matrix so that $\eta=m u$ and $\xi=a u+b t$ for independent variables $u,t$ and $mb\ne0$. Enlarge constants to the algebraic closure of $k(u)$. This contains all the added entries. Over this larger constant field the map in $t$ is multiplication by $b$ followed by translation. The assertion over this field follows from the isogeny property, and the group over the smaller field contains the resulting permutation group. This argument only needs nonzero integral coefficients, regardless of their prime divisors.
2. If the action on $d\ge5$ points contains $A_d$, extending the field by a tower of steps of degrees **strictly less than** $d$ cannot make any point rational. In one step the new permutation group has index at most the degree of the extension, by taking the compositum with the splitting field. The action on these cosets is trivial on $A_d$, since $A_d$ is simple and its order exceeds $(d-1)!$. Thus $A_d$ remains present. Iterate and use transitivity. The index bound also holds for extensions with inseparable part.

## The chain to be excluded

Take a nonempty string of slopes linked by equalities, relabelled $x_1,\dots,x_k$ within this section only. Write
$$
 x_i=a_i/b_i,\quad g_i=\gcd(a_i,r),\quad e_i=r/g_i,\quad d_i=a_i/g_i,
 \qquad 1<g_i<r.
$$
The fractions are reduced with positive denominators. Let $\Gamma_i$ be the determinant curve in the two determinant parameters $(X_i,Y_i)$ for slopes $x_i,r/x_i$. Its projection degrees are respectively $g_i,e_i$. The ratio $r/x_i=e_i b_i/d_i$ is reduced.

Let $\Delta_0,\dots,\Delta_k$ be pairwise independent forms, permitting arbitrary constant translates. We claim there are no points over $\overline F$ with
$$
 (X_i,Y_i)\in\Gamma_i,\qquad X_1=\Delta_0,\qquad
 X_{i+1}=\Delta_i-Y_i\ (1\le i<k),\qquad Y_k=\Delta_k.          \tag{1}
$$
There is no assumption that the different determinant curves vary independently.

For $k=1$ the independent pair cannot lie on a curve. For $k=2$, over $F(X_2)$ the point $Y_1$ still has full permutation group of degree $g_1>1$ by observation 1, since $X_2$ is algebraic over $k(\Delta_2)$. But $Y_1=\Delta_1-X_2$ would be rational. Assume henceforth $k\ge3$.

## Comparing the degrees at the two ends

Put $\ell=\gcd(n,r)$. It is $1$, $2$ or $3$, and if $\ell>1$ it occurs to the first power in $r$. This follows for even $n=2m$ from $r=m^2+1$, and for odd $n$ from $4r=n^2+3$. Write $r=\ell r_0$ and $h_i=\gcd(g_i,r_0)$. The equality step gives
$$
                 a_{i+1}=n d_i-e_i b_i,\qquad b_{i+1}=d_i,       \tag{2}
$$
with no further cancellation. For a prime $p\mid r_0$ we have
$$
            p\mid g_{i+1}\ \Longrightarrow\ p^{v_p(r)}\mid g_i.
$$
Indeed otherwise $p\mid e_i$, $p\nmid d_i$, and $p\nmid n$. In particular $h_{i+1}\mid h_i$. If $\ell>1$, divisibility of $g_i$ by $\ell$ alternates. In (2) the numerator vanishes modulo $\ell$ when $\ell\mid e_i$, and is a unit when $\ell\mid g_i$ since then $b_i$ is a unit.

Set $G=\max_i g_i$ and $H=\max_i e_i$. The preceding facts imply
$$
             G=\max(g_1,g_2),\qquad H=\max(e_{k-1},e_k).
$$
In the absence of the alternating prime this follows by monotonicity, and otherwise apply monotonicity on each parity. The larger of $G,H$ is at least 5. Indeed for $n\ge8$ we have $r\ge17$, and for $4\le n\le7$ the only composite $r$ is 10.

If $G>H$, use $i=1$ or $2$ with $g_i=G$. For $i=1$ take base $F$. For $i=2$ take base $F(Y_1)$, so $X_2=\Delta_1-Y_1$, with $Y_1$ algebraic over $k(\Delta_0)$. In either case observation 1 gives full $S_G$ on the possibilities for $Y_i$. But starting at $Y_k$ and moving backwards to $Y_i$ adjoins $X_k,X_{k-1},\ldots,X_{i+1}$ in steps of degrees at most $H$, using (1). This contradicts observation 2. When $H>G$, start with the degree-$H$ projection at $j=k$ or $k-1$, conditioning on $X_k$ in the latter case. Its unknown $X_j$ likewise cannot be reached by adjoining $Y_1,\dots,Y_{j-1}$ forward.

Finally let $G=H$. Choose $i\in\{1,2\}$ and $j\in\{k-1,k\}$ realizing the two maxima. Then $i\le j$. Equality of indices would imply $r=g_i^2$, impossible since $r$ lies strictly between consecutive squares for $n\ge4$. Thus $i<j$. Stripping off the possible factor $\ell$ in $g_i=e_j$ gives $h_i h_j=r_0$. If $p\mid h_j$, its full power in $r_0$ already divides $h_i$ by (2), a contradiction. So $h_j=1$, $h_i=r_0$. As the $g$'s are proper intermediate divisors, we must have $\ell>1$, $g_i=r_0$ and $g_j=\ell$. An earlier index $i-1$ would then have $g_{i-1}=r$ by alternation and monotonicity. A later index $j+1$ would have $g_{j+1}=1$. Hence $i=1$ and $j=k$. This argument for **any** maximizing choices also rules out a tie at $i=2$, and the parity monotonicity together with $g_i=r_0$ requiring $i=1$ rules out any further occurrence of $G$.

Now condition on $Y_1$. Over $F(Y_1)$ the possible $X_k$ still have group $S_H$ by observation 1 using the independent forms $\Delta_0,\Delta_k$. But $Y_2,\ldots,Y_{k-1}$ would recover $X_k$ in steps of degrees strictly below $H$. This contradicts observation 2 and completes the proof of (1)'s impossibility.

## Application to the elliptic recursion

Return to the original sequence of the theorem. Use the bundles and elementary modifications of [elliptic.md](elliptic.md) with the general points of [general-pairs.md](general-pairs.md), chosen over $k$. Take the geometric generic parameters $w,v$ for the line $L$ of degree $n$ and the translation. Use the single-step argument of [elliptic.md](elliptic.md), justified in every characteristic by [general-characteristics.md](general-characteristics.md). Recall the following details.

* A stable factor at an upper slope $x$ with nonconstant determinant avoids the finite exceptional list. The stable factors of the modified bundle at its bound $-r/x$ arise as $B^\vee$ where the pair of the input determinant and $\det B$ belongs to the determinant divisor. At $x=1$ or $\gcd(a,r)\in\{1,r\}$ the output determinant before twisting is constant.
* A strict input gives only constant factors at the bound before twisting. This follows by embedding in sums of stable test bundles of the bounding slope chosen over $k$. Filtration and left exactness therefore allow any nonconstant output at equality to be traced back to a single input at equality.
* In actual determinant coordinates, twisting an output of rank $d$ and slope $\lambda$ by $L$ and pulling it back by $t_v$ adds $d w-d\lambda v$, up to a constant. The determinant of $B^\vee$ contributes the negative of the parameter of $B$.

Start with $F_1=L$. If a first constant factor at an upper bound occurred **after** twisting, it could not follow a constant before twisting, since $d w-d\lambda v$ is nonconstant. Follow its ancestry backwards through the successive nonconstant outputs before twisting until the start or a constant output before twisting. These steps have intermediate gcds and all links between them attain equality. They have precisely form (1). In fact the initial parameter is an integer multiple of $w-\lambda_{\rm prev} v$ plus a constant, with $\lambda_{\rm prev}=0$ at $F_1$. Each further form is $d_i w+e_i b_i v$ up to a constant, and $b_{i+1}=d_i$ on an equality link. Constancy of the final parameter after twisting says exactly that $Y_k$ is the last such form plus a constant. These coefficient rows are pairwise independent because the successive $\lambda_i=-r/x_i$ are strictly decreasing. We have just excluded this chain.

It follows inductively that the upper slope bounds hold throughout and every factor at equality after twisting has nonconstant determinant. At the final bound $f(x_s)\le0$ this gives no sections, also when equality holds because all degree-zero stable factors are then nontrivial lines. Thus the dual of degree $s+1$ vanishes. Passing to ordinary general parameters uses openness of the full rank condition. The condition is nonempty over the geometric generic elliptic curve of each characteristic, hence on the irreducible family of elliptic embeddings with pairs discussed in [elliptic-exact.md](elliptic-exact.md). A nonempty open over an algebraically closed field has a rational point, including over an algebraic closure of a finite field. The passage for unrestricted relation spaces to every infinite field is as in [boundary.md](boundary.md).

For the rounded sequence of [elliptic-exact.md](elliptic-exact.md), that file supplies the reverse inequality throughout the elliptic family. This proves the exact minimum there. No equality for unrestricted spaces follows from that reverse inequality when $D_E>D$.

