# The central comparison with one-dimensional label factors

This is a uniform auxiliary rank theorem for even generator counts. Write $m\ge7$, $n=2m$, $r=m^2+1$, $\varepsilon=(-1)^m$. Work over an algebraically closed field whose characteristic does not divide $m r$, including characteristic zero. Put
$$
        c=m-1,\qquad a=mc+1,\qquad A=ma-rc=1,\qquad
        B=a-mA=(m-1)^2 .
$$

**Theorem.** For general common smooth data the small derivative of (1) in [comparison.md](comparison.md), with both input bundles of rank $c$ and degree $a$, has full column rank $r$.

The numerical hypothesis on actual chain inputs in the comparison lemma still matters. The theorem alone does not place those inputs below $a/c$ for arbitrary $m$. We prove the result on a nodal cubic, using two controlled collisions. The final interpolation argument is in [collision-separation.md](collision-separation.md).

## Cyclic point ideal and its deformations

Use the rational cubic with $0,\infty$ identified. The coordinate on both lists is the same. For the moment at the special data take
$$
                         (x_s,y_s)=(s,s^m),\qquad s\in\mu_r .
$$
Each list separately is reduced. The two lists will be made disjoint before testing the actual derivative. Use $L$ of degree $2m$ with general nonzero gluing $l$. As in [fourteen.md](fourteen.md), a degree-$d$ line of gluing $u$ has top coefficient $u$ times constant, with basis $1+u z^d,z,\ldots,z^{d-1}$.

Let $P_i,Q_i$ be the degree-$m$ lines with parameters
$$
                      u\in\mu_r,\qquad v=\varepsilon u^m ,
$$
using $i$ for the label $(u,v)$. Take $U,V$ of rank $m$, splitting $(m+1,m,\ldots,m)$ on the normalization and cyclic gluing $C_\varepsilon$ sending $(b_0,\ldots,b_{m-1})$ to $(\varepsilon b_{m-1},b_0,\ldots,b_{m-2})$. These are stable by the elementary argument of [fourteen.md](fourteen.md). The maps $P_i\to U$, $Q_i\to V$ have respective columns
$$
 a_u(z)=(1+\varepsilon u^{-m}z,u^{-1},\ldots,u^{1-m})^t,\quad
 b_v(w)=(1+\varepsilon v^{-m}w,v^{-1},\ldots,v^{1-m})^t.
$$
By stability and Euler characteristic one, these span the two Hom spaces.

There is an exact sequence
$$
    0\longrightarrow U^\vee\boxtimes V^\vee
      \xrightarrow{\ \phi\ }\bigoplus_i P_i^\vee\boxtimes Q_i^\vee
           \longrightarrow I_Z\longrightarrow0                   \tag{1}
$$
with rows dual to $a_u\otimes b_v$. Here and below $Z$ denotes the marked pairs. We give details to include both parities. In the basis $e_j(t)=t^j$ on $t=u^{-1}\in\mu_r$, the columns up to constant scalings are the products from the two rows
$$
    (1+\alpha t^m,t,\ldots,t^{m-1}),\qquad
    (1+\beta t^{m^2},t^m,\ldots,t^{m(m-1)}),
               \quad \alpha=\varepsilon z,\quad \beta=w.
$$
The interior products give all exponents except $0,\ldots,m-1$ and $m,2m,\ldots,m^2$. The products with one constant coordinate leave the relations $e_j+\beta e_{j-1}$ and $e_{mk}+\alpha e_{m(k+1)}$, $1\le j,k<m$. Modulo them the last column has coefficients
$$
         1-\varepsilon\alpha\beta^m,\qquad \beta-\varepsilon\alpha^m
$$
on $e_0,e_{m^2}$. Thus the rank drops exactly on $Z$, simply, with no extra points over the node by the chart at zero and gluing. The two determinant twists cancel since $\prod u=\prod v=\varepsilon=(\det C_\varepsilon)^m$. The maximal minors now give (1) by the local two-parameter elimination in [nodal-resolution.md](nodal-resolution.md). Each minor is nonzero as a section, since at $(0,0)$ the columns give all exponents from 0 through $r-2$. The identical column calculation with $\alpha=u,\beta=v$ describes paired evaluation on $P_i,Q_i$. Its kernel is a line and its rank-drop equations in the variable parameters have independent differentials at every label. A section $s_i$ generating the kernel has coefficient array in the above line bases
$$
 (s_i)_{00}=1,\quad (s_i)_{j0}=(-1/v)^j,\quad
 (s_i)_{0k}=(-u)^k,\quad (s_i)_{jk}=0\quad (1\le j,k<m).
                                                                  \tag{2}
$$

We may prescribe arbitrary formal perturbations of the marked pairs near these data. To justify this, vary all $2r$ label parameters freely, varying the two bundle gluings to keep the determinant twists trivial. The required $m$-th roots lift since $m$ is invertible. Use the same columns with these gluings in place of $\varepsilon$. The simple maximal-minor drops lift uniquely in the smooth charts. There are no additional drops near the special fiber by properness, so the resolutions persist. Conversely each label is recovered from the marks by the two transverse evaluation equations just checked, since its cofactor is nonzero and vanishes there. Thus the map from labels to marks has a left inverse on completed local rings in the sense of formal parameter spaces. Their dimensions are equal, so its linear part is invertible. This gives the asserted freedom of perturbation.

## Tests on the ordinary cokernel

On the evaluation of $U,V$ the cokernel has dimension one, by (1) tensored by $U\boxtimes V$ and the vanishing of positive cohomology for $P_i^\vee U,Q_i^\vee V$. Its dual generator has blocks $\kappa_s$ on the marked pairs. At every pair the block spans the kernel of the fiber of $\phi$, in $U_{x_s}^\vee\otimes V_{y_s}^\vee$, up to a nonzero scalar. Here is a local justification. Splice (1) with the ideal exact sequence and tensor by $U\boxtimes V$. The map from the values on $Z$ to the top cohomology of $\operatorname{End}U\boxtimes\operatorname{End}V$ is the twofold connecting map and kills the image of paired evaluation. Pair this top cohomology by Serre duality with the identity on the exterior product, trivializing the dualizing line. Locally at a point the spliced resolution, after eliminating unit entries, is the Koszul resolution on two regular parameters. Its top generator is exactly the kernel line of $\phi$ on that fiber. The local Ext pairing evaluates an input vector against that generator, multiplied by the nonzero change of the volume form to the two parameters. Indeed in the dual Koszul complex the last map has image the maximal ideal, so this pairing is the residual coefficient on that one-dimensional quotient. This proves the assertion at each point. In particular the blocks deform along with (1).

At the cyclic data we may therefore use, up to independent nonzero point scalars, the arrays
$$
 (\kappa_s)_{00}=1,\quad(\kappa_s)_{j0}=(-1/y_s)^j,\quad
 (\kappa_s)_{0k}=(-x_s)^k,\quad(\kappa_s)_{jk}=0\quad(1\le j,k<m).
                                                                  \tag{3}
$$
Indeed these are in the indicated kernels by the same column elimination, now in the **unscaled** column bases of $a_u,b_v$. In those bases the extra factor on the second interior coordinate $k$ is $\varepsilon^k$, converting $(-\varepsilon x_s)^k$ to $(-x_s)^k$. We only use which point scalars are nonzero.

## The auxiliary input and ordinary sections

At $x$ take the following quotient of a fixed space $W$ of dimension $a$. The vectors of $W$ are polynomials of degree at most $m$ with $c=m-1$ components. Their top coefficients in components $j=1,\ldots,m-2$ equal the constant of component $j-1$. The top in component zero is free. This is evaluation of the section bases of the cyclically glued bundle of type $(c,a)$ with its gluing parameter specialized to zero. Indeed before specialization the first component has one more degree, whose coefficient is that parameter times the last constant. Use the same input on the reversed list in coordinate $1/y$, so that the reversed pairs in the input and output coordinates are again $(X,X^m)$. Only the evaluation matrices are specialized in this way. They retain their individual surjections by the free internal coefficients.

Form the one-step bundle $F\subset W\otimes L$ by modification at $y_s$ by the evaluations of $W$ at $x_s$. The reversed version is $G$. Each has rank $a$ and degree $ma+1$. For $t\ne0$ denote by $P$ the line of degree $m$ and gluing $u=-lt$. We compute the sections of $FP^\vee$ in the ambient $W$ coordinates, with variable $z$ on the output curve. Put
$$
             b_j=t^{-mj},\qquad K_0=-m(m-2).
$$
Label the constant coordinates of $W$ by $(0,j)$, $0\le j\le m-2$, the free top by $(0,-1)$, and the internal ones by $(d,j)$, $1\le d<m$, $0\le j\le m-2$. A generating section $f(t,z)$ is
$$
\begin{aligned}
 f_{d,j}&=b_j(t^d-z^m t^{d-1})\qquad(1\le d<m),\\
 f_{0,j}&=\sum_{q=0}^{j+1}(-z)^q b_{j-q}
     -\varepsilon\sum_{q=j+2}^{m}(-z)^q t^{-1}b_{j+m-q}
                                  \qquad(-1\le j\le m-2).
\end{aligned}                                                     \tag{4}
$$
In particular the vector $f(t,0)$ consists of all powers $t^{K_0},\ldots,t^m$ in a fixed order.

For verification, write $v_{d,q}$ for the vector of coefficients in the two variables $X^d z^q$, with $d,q$ from zero to $m$. At $z=X^m$ the condition modulo $X^r-1$ kills the interior coefficients and gives
$$
             v_{d,m}=-v_{d-1,0},\quad v_{0,q}=-v_{m,q-1}
                         \qquad(1\le d,q\le m).
$$
The output gluing $v_{d,m}=-t^{-1}v_{d,0}$ then forces $v_{d,0}=t^d v_{0,0}$. Input gluing makes component $j$ of $v_{0,0}$ equal to $b_j$ times component zero. In the second recurrence component $j\ge1$ at time $q$ is minus component $j-1$ at time $q-1$. The free tops at times $1,\ldots,m-1$ are uniquely determined by the last time $m$, since the $m-1$ components trace back to those distinct tops. This proves uniqueness and gives (4). Thus the section dimension is one, also for the reversed computation with gluing $v$ in place of $u$. Riemann–Roch gives zero first cohomology after these twists, and also before them by multiplying by sections of the positive lines.

## All dual rows and their residues

Let $\alpha:F\to U$ be a morphism. In the ambient frame its rows are meromorphic on the output curve with at most simple poles at the $y_s$. Composition with (4) gives
$$
                \alpha(z) f(t,z) = a_{-lt}(z) N(t) .              \tag{5}
$$
It suffices to check this for a general $t$, by the dimension of the Hom between $P,U$. Reading the first component at zero shows that $N(t)$ is a Laurent polynomial. The assignment is injective since $f(t,z)$ for varying $t$ spans $W$ at $z=0$ and hence at a general $z$.

We record exact bounds. Reading all components at zero restricts the exponents of $N$ to $L_0=K_0+m-1$ through $m$. At any general $z$, the coordinates of $f$ lie in the hyperplane of Laurent polynomials supported from $K_0-1$ through $m$ with
$$
                    [t^{K_0-1}]=\varepsilon z[t^m].
$$
Only $f_{0,-1}$ has either extreme. Thus the first row of (5) imposes $[t^m]N=\varepsilon l^{-m}[t^{L_0}]N$. The resulting space has dimension $m-L_0=(m-1)^2=B$. Riemann–Roch gives at least $B$ morphisms, so these are all the constraints and $\operatorname{Hom}(U,F)=0$ by duality. Exactly the same applies to $G,V$.

For the collision calculation take only the $B-1$ rows corresponding to
$$
              N(t)=t^p,\qquad p=mh+d,\quad
              3-m\le h\le0,\quad 0\le d<m .                     \tag{6}
$$
In the polynomial coordinates of (4) the following row operation holds for $0\le j\le m-2$:
$$
 f_{0,j}+z f_{0,j-1}
       +\sum_{b=1}^{m-1}z^{m(m-b)+1} f_{b,j}
                        =(1-z^r)b_j .                            \tag{7}
$$
Indeed adding the first two terms cancels all but $b_j-z^{m+1} t^{m-1}b_j$, and the sum telescopes. For a row polynomial $C(t)=\sum C_k t^k$ of (5) arising from (6), the two extreme coefficients vanish. Eliminate internal terms by $f_{b,j}$, replacing $t^b b_j$ modulo them by $z^{mb}b_j$. Consequently, after multiplication by $1-z^r$ and specialization at $z=Y\in\mu_r$, the row of $\alpha$ is
$$
           \sum_{j=0}^{m-2}\left(\sum_{b=0}^{m-1}
                         Y^{mb} C_{-mj+b}\right) E_{j}(Y^{-m}),
                                                                  \tag{8}
$$
where $E_j(X)$ is component $j$ of evaluation on $W$. The coefficients $C_k$ here are evaluated at $z=Y$. This follows from (7) since $Y^{-m^2}=Y$. Formula (8) gives the residues up to a nonzero scalar independent of the row and label.

Finally (1) with the proved vanishings identifies the ordinary join kernel with the $r$ columns $s_i(f_i\boxtimes g_i)$, where $f_i=f(-u/l,-)$ and $g_i$ is the reversed section at $-v/l$. The cokernel tests use $\alpha,\beta$ and (3) as in [fourteen.md](fourteen.md). All section dimensions just computed persist on a neighborhood of the cyclic data by Riemann–Roch and openness, so the kernel columns and the selected dual rows lift in the perturbation. The sections and maps here are computed using the one-step bundles even at coincident lists. At disjoint lists the ordinary joining matrix is precisely the contraction matrix in [comparison.md](comparison.md). The [two-collision argument](collision-separation.md) completes the proof.
