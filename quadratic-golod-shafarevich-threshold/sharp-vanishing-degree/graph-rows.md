# Multi-column comparison at a cyclic graph

Use characteristic zero, $A\ge2$, $m\ge3A+3$, $c=m-A$, $a=mc+1$, $r=m^2+1$, $B=a-mA$, $\varepsilon=(-1)^m$. This note derives the rows and their limits needed in a multi-column version of [cyclic-comparison.md](cyclic-comparison.md). It concerns an auxiliary rank problem.

Keep the nodal cubic, the cyclic resolution, its labels $(u,v)$, its kernel sections $s_i$ and cokernel functional $\kappa$ from that note, at $(X,Y)=(s,s^m)$ with $s\in\mu_r$. Use $W$ of [opposite-graph.md](opposite-graph.md) on each side. The left auxiliary input and output coordinates are $(X,Y)$ and the right ones $(1/Y,X)$. A common scaling of the physical second list to $\rho Y$ is allowed. In formulas on that curve use coordinate $Y$ and gluing $l\rho^{2m}$ for the line of sections with physical gluing $l$. For a single calculation denote the applicable gluing by $l_0$. We use the same space $W$ in the new input coordinates. Evaluation matrices remain limits of honest cyclic input matrices as in the one-column case.

## The full graph and its high sections

We first use any $r$ marks on the graph with input $x$ and output $y=x^m$, with all outputs separately distinct. Write $F$ for the one-step modification and $F_0$ for its normalization twisted down by degree $m$. There is an exact sequence on the normalization
$$
        0\longrightarrow\mathcal O(A)\longrightarrow F_0
                 \longrightarrow\mathcal O^{mc}\longrightarrow0.   \tag{1}
$$
Indeed before the modification the map
$$
 W\otimes\mathcal O_y\longrightarrow
                    (\pi_*\mathcal O_x(m))^c,\quad \pi(x)=x^m
$$
is evaluation of the component polynomials. In coordinates $1,x,\ldots,x^{m-1}$ each copy on the right has splitting $\mathcal O(1)\oplus\mathcal O^{m-1}$. The component entries are $w_{0,j}+y w_{0,j-1}$ and the internal entries $w_{d,j}$. This is onto even at infinity and its kernel is $\mathcal O(-c)$ with vector
$$
               R_{0,j}(y)=(-y)^{j+1},\qquad R_{d,j}(y)=0\ (d>0)
$$
where $-1\le j<c$ in the first formula. Twist by degree $m$ and impose the modifications. The kernel remains the twisted kernel. The image is the subbundle of modified sections obtained by dividing out the marked polynomial $Z(x)$ of degree $r$ on the source of $\pi$, since each evaluation kills exactly the value on the specified branch. This gives $(\pi_*\mathcal O_x(m+m^2-r))^c=\mathcal O^{mc}$, proving (1).

For a degree-$m$ line $P$ with gluing $u$ there are $A-1$ sections of $FP^\vee$ given by $y^\ell R(y)$, $1\le\ell<A$. We call these high sections. They vanish at the two endpoints. A map $\alpha:F\to U$ to a rank-$m$ bundle of splitting $(m+1,m,\ldots,m)$ kills the positive subline of (1) after untwisting. Consequently composing with any high section gives zero.

On the cyclic marks there is also a primary section. In the notation $t=-u/l_0$, $b_j=t^{-mj}$ it is
$$
\begin{aligned}
 f_{d,j}&=b_j(t^d-y^m t^{d-1})\qquad(1\le d<m),\\
 f_{0,j}&=\sum_{q=0}^{j+1}(-y)^q b_{j-q}
     -\varepsilon\sum_{q=j+A+1}^{m}(-y)^q t^{-1}b_{j+m-q}
                                  \qquad(-1\le j<c).
\end{aligned}                                                       \tag{2}
$$
These are a basis together with the high sections. In fact the recurrences after formula (4) of [cyclic-comparison.md](cyclic-comparison.md) still determine all constants from the constant of component zero. The top-time equations of the $c$ components determine the free top coordinates at times $m-c,\ldots,m-1$, leaving precisely times $1,\ldots,A-1$ free. Tracing the recurrence gives (2) when those free entries are zero. Thus $h^0(FP^\vee)=A$, $h^1(FP^\vee)=0$ at the cyclic point, and these dimensions persist locally, as does $h^1(F)=0$.

## Rows at the cyclic marks

For the cyclic target with gluing parameter $\varepsilon$, write $\alpha f=a_{-l_0t} N(t)$ as in (5) of the one-column proof. The same spanning argument gives injectivity in $\alpha$. The possible rows are precisely
$$
       N(t)=t^{-mj+d},\qquad 0\le j\le c-2,\quad 0\le d<m,            \tag{3}
$$
and their span. To see the upper bound put $K=-m(c-1)$. Reading all components at zero gives support $[K+m-1,m]$. In each coordinate of $f$ the coefficient at $K-1$ equals $-\varepsilon(-y)^A$ times the coefficient at $m$. Indeed both extremes in $f_{0,j}$ come from the terms at $q=j+A+1$ and $q=j+1$ respectively. This common ratio argument also applies for $A=1$, where the extremes need not be confined to the free top coordinate. For $A>1$ comparing with $(1+l_0^{-m}yt^{-m})N(t)$ forces both extreme coefficients of $N$ to vanish. This gives the bound (3).

For the reverse inequality $\operatorname{Hom}(U,F)$ contains maps through the positive line in (1) in each input component $k$. Use $y^\ell R(y)$ for $1\le\ell\le A-1$ if $1\le k<m$, and $1\le\ell\le A-2$ if $k=0$, since that input summand has one extra degree. All descend by vanishing at both endpoints. This gives $m(A-1)-1$ independent maps. Riemann–Roch and duality give at least $B+m(A-1)-1=m(c-1)$ rows, proving equality and exhausting the reverse Hom. These dimensions persist locally on the graph by the same lower bound.

The residue formula (8) of the one-column note applies unchanged with $0\le j<c$, since its telescoping identity (7) follows also from (2). In particular for a single power $-mj'+d'$ in a component with coefficient $C$ the row of $(1-y^r)\alpha$ at a mark $Y$ is
$$
                    C\, Y^{md'} E_{j'}(Y^{-m}).                     \tag{4}
$$
Here $E_j$ denotes the component evaluation on $W$. In row $p=-mj+d$ of (3) the powers in target component $k>0$ are $p-k$ with coefficient $(-l_0)^{-k}$. In component zero they are $p,p-m$ with coefficients $1,l_0^{-m}Y$.

## Lifting through a transverse deformation

At a mark write $b(Y)$ for the derivative of $x^m-y$ in a deformation transverse to the graph. Choose distinct nonzero $q_1,\ldots,q_{A-1}$ with $1-l_0^{-m}q_i^2\ne0$. Write
$$
 b(Y)=\sum_{s=1}^{m-2}\left(\sum_{i=1}^{A-1}q_i^s\right)Y^{-s}
            +\sum_{s\in\mathcal F}b_s Y^{-s},\qquad
 \mathcal F=\{md,md+m-1:0\le d<m\}\cup\{m^2\}.                    \tag{5}
$$
The coefficients $b_s$ are free. Define
$$
       E(T)=\prod_{i=1}^{A-1}(T+q_i).
$$
The $B$ rows of the general fiber have a limiting subspace containing all rows with coefficients $n_{j,d}$ in (3) for which
$$
                   E(T)\ \mid\ \sum_{j=0}^{c-2} n_{j,d}T^j
                   \quad\text{for every }d .                       \tag{6}
$$
This subspace in (6) has dimension $m(c-A)=B-1$.

Here are the details of the limit. Compute $\operatorname{Hom}(U,F)$ by the kernel of evaluation from $H^0(W\otimes LU^\vee)$ to the imposed values of the modification tensored by $U^\vee$. The source bundle has vanishing first cohomology by its positive splitting and surjective endpoint difference. The dual of the cokernel is $\operatorname{Hom}(F,U)$ by duality. Concretely the action of a row on a value at $Y$ is its residue with differential $dy/y$, by the connecting map for the elementary modification. In (4) this contributes the common scalar $-1/r$, since the residue of $(dy/y)/(1-y^r)$ at $Y$ is $-1/r$. Thus the first derivative of this evaluation on a reverse Hom column $y^\ell R(y)$ in component $k$ pairs with (4) by summing, up to that scalar,
$$
                    C(-1)^{j'}\sum_{Y\in\mu_r}
                                Y^{j'+\ell+md'}b(Y).              \tag{7}
$$
Indeed $E_{j'}(x)R(y)=(-y)^{j'}(x^m-y)$. The columns vanishing at the node lift to the ambient section space for all gluings, so these derivatives require no gluing correction.

For $k>0$ the exponent $p-k$ has $j'=j+[k>d]$ and $d'=d-k+m[k>d]$. Then $1\le j'+\ell\le m-2$. Fourier summation in (7) picks only $d'=0$, hence $k=d$. For each such $d$ the equations on $\ell=1,\ldots,A-1$ become
$$
        \sum_i q_i^\ell \sum_j n_{j,d}(-q_i)^j=0 .
$$
They are independent by Vandermonde. For $k=0$ the extra term from $p-m$ contributes an additional two to the exponent, with relative coefficient $-l_0^{-m}$. Now $1\le j+\ell\le j+\ell+2\le m-2$. Only $d=0$ contributes. The equations have the same form with weights $q_i^\ell(1-l_0^{-m}q_i^2)$ for $\ell=1,\ldots,A-2$, again independent. In particular (6) kills all these columns. The first-order matrix has full column rank $m(A-1)-1$.

To see that these calculations give the actual limiting rows, split off a unit minor of evaluation of its rank on the graph. The remaining block vanishes there, and after division by the transverse parameter has the computed full column rank. Thus the dual rows on the generic fiber have dimension $B$, with limit precisely the annihilator of this derivative in the old dual rows. In particular (6) lifts. This reasoning works with extra formal parameters along the graph, since the split rank on the graph is constant and the minor of the divided block is a unit near the point.

For the two graphs choose independent transverse parameters $\delta,\tau$ at the cyclic pairs by prescribing
$$
          X^m-Y=\delta b_L(Y_0),\qquad Y^{-m}-X=\tau b_R(X_0),
                                                                    \tag{8}
$$
with $X_0,Y_0$ the original coordinates and independent choices of (5). The Jacobian is invertible since $r\ne0$. These moving marks are allowed by the resolution deformation in [cyclic-comparison.md](cyclic-comparison.md). Each of the two sets of rows can thus be lifted over both parameters, with the right graph exact at $\tau=0$.

## The row space seen by a high section

On the exact graph of (1) define
$$
      \Lambda_z(\alpha)_d=\sum_{j=0}^{c-1}(-z)^j
                    [w_{d,j}]\alpha_{0}(0),\qquad 0\le d<m,        \tag{9}
$$
where the subscript zero means the first component, and ambient coordinates are used at the node. For every fixed $z$ the entire vector-valued meromorphic function
$$
                            \alpha(y)R(z)
$$
depends linearly on just the $m$ numbers (9). This assertion holds on the graph before taking a cyclic limit, for arbitrary nearby marked points and target cyclic gluings.

To prove it, factor the normalized morphism through the quotient in (1). Write its rows in the $j$-th block as $B_{k,j}$ for $1\le k<m$ and $B_{0,j}+y B_{m,j}$ for component zero. The quotient is computed by reducing each component polynomial divided by $Z(x)$ in the fiber $x^m=y$. At zero its coordinates are an invertible matrix $L_*$ applied to $(w_{0,j},w_{1,j},\ldots,w_{m-1,j})$. At infinity they are an invertible matrix $R_*$ applied to $(w_{0,j-1},w_{1,j},\ldots,w_{m-1,j})$, with the twist understood. Both matrices are independent of $j$. This follows either by the two bases of $\pi_*\mathcal O_x(m)$ used in (1), or by the fact that the modification changes no fiber over the endpoints and division by $Z$ is the same in all components.

Put $D_{k,j}=B_{k,j}L_*$ for $0\le k<m$. The gluing of the morphism forces $(D_{k,c-1})_0=0$ since $w_{0,c-1}$ does not occur at infinity. For $1\le k\le m$, the row $B_{k,j}R_*$ is the nonzero gluing scalar for that row times
$$
           ((D_{k-1,j-1})_0,(D_{k-1,j})_1,\ldots,(D_{k-1,j})_{m-1})
$$
with the missing term at $j=0$ set to zero, using $k=m$ for the top of component zero. Summing with weights $(-z)^j$ therefore determines each weighted $B_k$ successively from (9), since the shift multiplies the first entry by $-z$. For the constant vector $R(z)$ the component polynomials evaluate to $(-z)^j(y-z)$. Their division by $Z$ is the same up to these weights. This proves the assertion.

In particular every tested derivative contribution obtained by applying a rank-one endomorphism $a\mapsto g\,a(z)$ to a high section on this side is in the image of $\Lambda_z^\vee$ on the dual of the row space, since its varying side uses the fixed vector $R(z)$ times a scalar. The ordinary contribution on this side is zero. At the cyclic limit, on (6), $\Lambda_z$ is just evaluation at $-z$ of the $m$ coefficient polynomials. For distinct nonzero $z_1,\ldots,z_{A-1}$ disjoint from the roots in this evaluation, the stacked map is onto $k^{m(A-1)}$ by interpolation. The same holds in the lifted row space along the exact graph. The subspace of tests with all these values zero specializes to a space containing the rows of (6) with the additional common factor
$$
                     \prod_{h=1}^{A-1}(T+z_h).
$$
Indeed a surjective matrix over the local base has a splitting, so all kernel vectors lift. This last subspace permits arbitrary multipliers of degrees $0,\ldots,m-3A$.
