# Nodal gluing, interval resolution and linear equations

## The nodal test

Take the integral nodal rational cubic obtained by identifying $0$ and $\infty$ on $\mathbb P^1$. In affine coordinate $z$ a degree-$d_0$ line with gluing $h$ has top polynomial coefficient equal to $h$ times its constant coefficient. For $d_0>0$ its row of basis sections is
$$
                    p_h^{d_0}(z)=(1+hz^{d_0},z,\ldots,z^{d_0-1}).
$$
For rank $k$ use normalization splitting $\mathcal O(m+1)\oplus\mathcal O(m)^{k-1}$ and top-coefficient vector $C_h$ times the constant vector, where
$$
                 C_h(b_0,\ldots,b_{k-1})=(h b_{k-1},b_0,\ldots,b_{k-2}).
$$
Call this bundle $E_k(h)$, with the coordinate understood.

These bundles are stable. Twist off the degree-$m$ line of gluing 1. For a torsion-free subsheaf of rank $0<e<k$ let $S$ be the saturation of its pullback modulo torsion in the normalization bundle. It has degree at most one. If $\nu$ denotes normalization, the subsheaf embeds in $\nu_* S$ with colength at least $2e-\dim(C_h S_0\cap S_\infty)\ge e$, by imposing the gluing on the two endpoint fibers. Thus its degree on the cubic is at most $\deg S$. A destabilizing subsheaf would have degree at least one, requiring equality everywhere. In degree one $S$ contains the $\mathcal O(1)$ summand and its remaining directions are a constant subspace of the trivial part, by the splitting theorem on $\mathbb P^1$. The resulting common fiber subspace contains the first coordinate vector and is invariant under $C_h$, forcing dimension $k$.

Use coordinates $z$ and $w=z/\rho$ on two copies of the same curve. Let
$$
 \lambda=2,\quad \rho=3,\quad L=(14,\lambda)\ \text{in } z,\qquad
    C=E_6(5)\ \text{in } z,\quad D'=E_6(7)\ \text{in }w .
$$
In $w$ the gluing of $L$ is $\lambda\rho^{14}$. Let $z_i$ run through the 50th roots of unity and put $w_i=z_i^m$. The pair has coordinates $(z_i,w_i)$ in the respective charts, thus physical coordinates $(z_i,\rho w_i)$. The points in each list are distinct and $\rho^{50}\ne1$ ensures disjointness. Denote the set of pairs by $Z$.

## An interval resolution at this special fiber

Write $\epsilon=(-1)^m=-1$. On the respective copies take $U=E_m(\epsilon)$ and $V=E_m(\epsilon)$. For each $u\in\mu_{50}$ take $v=\epsilon u^m$ and lines $P_u=(m,u)$ in $z$, $Q_u=(m,v)$ in $w$. The columns
$$
 a_u(z)=(1+\epsilon u^{-m}z,u^{-1},\ldots,u^{1-m})^t,\quad
 b_u(w)=(1+\epsilon v^{-m}w,v^{-1},\ldots,v^{1-m})^t
$$
define maps $P_u\to U,\ Q_u\to V$ by gluing. Their tensor products, dualized, give the rows of a map with 49 columns and 50 rows,
$$
        U^\vee\boxtimes V^\vee
          \longrightarrow\bigoplus_u P_u^\vee\boxtimes Q_u^\vee.       \tag{1}
$$

Here is the degeneracy calculation. In the variable $t=u^{-1}$, up to fixed nonzero column scalings these rows are
$p_{\alpha}^m(t)\otimes p_{\beta}^m(t^m)$ with $\alpha=\epsilon z,\ \beta=w$.
In the basis $e_j=t^j$ of functions on the roots, the interior columns are distinct $e_{j+mk}$ with $1\le j,k<m$. The missing exponents are $0,\ldots,m-1$ and $m,2m,\ldots,m^2$. The columns indexed by $j0$ and $0k$ give respectively $e_j+\beta e_{j-1}$ and $e_{mk}+\alpha e_{m(k+1)}$ for $1\le j,k<m$. Their quotient leaves a free basis $e_0,e_{m^2}$. The last column has coordinates
$$
                 1-\epsilon\alpha\beta^m,\qquad \beta-\epsilon\alpha^m.
$$
Their ideal cuts out exactly $Z$ reduced, since substitution gives $\alpha^{50}=1$ and $601\nmid 50$. The locus avoids both nodes, which can be checked on the branches with coordinate zero by gluing. Thus (1) is injective, with cokernel $I_Z$ via signed maximal minors. In detail, off $Z$ there is a unit maximal minor. At each point of $Z$ elementary operations leave a two-entry column of regular parameters, with cokernel the ideal they generate. The determinant twist is trivial since $\prod u=\prod v=\epsilon=(\det C_\epsilon)^m$ and the degrees match.

Each cofactor is a nonzero section of $P_u\boxtimes Q_u$ vanishing on $Z$. Indeed at $z=w=0$ the matrix consists up to scalings of exponents $0$ through $48$ on the roots, so every row deletion is invertible. The same column calculation applied to $p_u^m(z_i)\otimes p_v^m(w_i)$ gives a one-dimensional space of vanishing sections. A generator $s_u$ in these bases has coefficients
$$
         s_{j0}=(-1/v)^j,\qquad s_{0k}=(-u)^k,\qquad
         s_{jk}=0\quad(j,k>0).                                      \tag{2}
$$
Hence the cofactor maps can be represented up to nonzero scalars by (2).

## Exact linear algebra

For the one-step modification $F$ of $C$ set $Z_i=\operatorname{ev}_{C,z_i}$ and $y_i=\rho w_i$. In the ambient space of 43 copies of $L$, a section of $F P_u^\vee$ is a column of polynomials in the basis $p^m_{\lambda/u}$ with coefficient matrix $f$ of size $43$ by $7$. It satisfies
$$
                         Z_i f\, p^m_{\lambda/u}(y_i)^t=0
                               \quad\text{for all }i.                 \tag{3}
$$
For $G Q_u^\vee$ reverse the roles, using $w_i$, $z_i/\rho$, $D'$, $\lambda\rho^{14}$ and $v$. In the nodal model the exact calculation checks the individual surjections and obtains nullity one for all 100 systems. Their Euler characteristics equal one, so their $H^1$ groups vanish. Multiplication by a nonzero section of $P_u$ or $Q_u$ on this integral curve has torsion cokernel. It follows that $H^1(F)=H^1(G)=0$ as well.

A morphism $F\to U$ is represented away from the modification points by a matrix
$$
                 \alpha(z)=\sum_i \frac{D_i Z_i}{z-y_i},
                       \qquad D_i\in\operatorname{Mat}_{7\times6}.
$$
Indeed only simple poles are allowed, and each residue must kill $\ker Z_i$, by the elementary modification. Such $D_i$ are unique by surjectivity. There is no polynomial part since the row degrees of $U\otimes L^{-1}$ on the normalization are $-t_j$ with $t_j=m-[j=0]>0$. Put $H_k=\sum_i y_i^k D_i Z_i$. Regularity at infinity and descent at the node say exactly
$$
          (H_k)_j=0\ (0\le k<t_j-1),\qquad
             \lambda(H_{t_j-1})_j=-(C_\epsilon H_{-1})_j.
$$
The verifier first solves the row conditions and then the gluing equations. It checks the original equations on the resulting basis. It obtains dimension 36 in each direction. The cubic has trivial dualizing sheaf, so Riemann–Roch and duality give $H^0(F\otimes U^\vee)=H^0(G\otimes V^\vee)=0$ since the Euler characteristics are $-36$.

Tensor the resolution (1) with $F\boxtimes G$. The vanishings just proved and Künneth identify the kernel of the ordinary join $M$ exactly with the direct sum of the 50 lines
$$
                         s_u(f_u\boxtimes g_u),
$$
where $f_u,g_u$ are the two solutions of (3), chosen nonzero. At the join, $F_{z_i}$ and $G_{w_i}$ identify with the unmodified ambient fibers. This computes the required kernel in the actual spaces of (1) of [comparison.md](comparison.md).

It remains to test the induced derivative. Define $7$ by $7$ matrices $K_i$ by (2) with $u,v$ replaced by $z_i,w_i$, and multiply each by $w_i^{-1}$. The verifier checks the entire identity
$$
                  \sum_i\operatorname{ev}_{U,z_i}^t K_i
                              \operatorname{ev}_{V,w_i}=0 .
$$
Consequently the forms with blocks $\alpha(z_i)^t K_i\beta(w_i)$, where $\alpha:F\to U,\ \beta:G\to V$ run over the two bases just computed, annihilate the image of $M$. It is sufficient to use them as tests on the cokernel.

Use $T$ in the basis $p_\lambda^{14}$, filling its entries in row-major order by starting at 1234 and at **each** entry updating $s\gets48271s\bmod 2147483647$ and taking $s\bmod601$. The code computes the derivative on each kernel line by direct polynomial sampling. For example the first term at pair $i$ applies $x_i T$ to the vector of sections $f_u(z)s_u(z,w_i)$ and uses the ordinary value $g_u(w_i)$ on the right. The second term uses the ordinary left value and $y_i T$ on the right, here writing $y_i$ for the evaluation functional in the derivative. The samples on both sides are at physical coordinates $1,\ldots,14$, so in the second chart they are divided by $\rho$. The sampling matrix is checked invertible. The resulting differences are paired with the displayed annihilators and summed over the 50 pairs.

