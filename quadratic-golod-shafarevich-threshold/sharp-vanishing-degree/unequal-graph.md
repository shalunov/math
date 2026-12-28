# Unequal cyclic charts and consecutive moments

Here $|p-q|=1$, $r=pq+1$, $n=p+q$, $e_j=(-1)^j$, over an algebraically closed field of characteristic zero. Take $p,q\ge100$. The two orders of $p,q$ are allowed. This is an auxiliary calculation for the small comparison.

## The cyclic resolution

At the marks $(X,Y)=(s,s^p)$ for $s\in\mu_r$ put
$$
                   u^r=e_p,\qquad v=(-u)^q .
$$
Then $v^r=e_q$, $u=(-v)^{-p}$. Use the resolution of [cyclic-comparison.md](cyclic-comparison.md) with these line labels of degrees $p,q$. The targets $U,V$ now have ranks $q,p$, respectively, and lower splitting degrees $p,q$, respectively, with one summand one degree higher. Their cyclic gluings have parameters $e_q,e_p$. In particular
$$
                 a_u=(1+e_q u^{-q}X,u^{-1},\ldots,u^{1-q})^t
$$
and analogously $b_v$ with $p,q$ interchanged. The stability argument after twisting off the lower degree is unchanged. We detail the identities behind the resolution to fix all parity conventions.

In the column calculation with $t=u^{-1}$ one has $t^r=e_p$ and $v^{-1}=e_q t^q$. Removing constant column scalings, take the two rows
$$
  (1+\alpha t^q,t,\ldots,t^{q-1}),\quad
  (1+\beta t^{pq},t^q,\ldots,t^{q(p-1)}),
        \qquad \alpha=e_q X,\quad\beta=e_p Y .
$$
After the interior columns and the two sets of boundary columns the remaining coefficients are $1-\alpha(-\beta e_p)^q$ and $\beta-(-\alpha)^p$, from the recurrences $t^j+\beta e_p t^{j-1}$ and $t^{qk}+\alpha t^{q(k+1)}$. They give exactly the transverse simple drops at the marks. There is no drop at zero in either coordinate and the gluing covers infinity. The determinant identities are $\prod u=e_p=(\det C_{e_q})^p$ and $\prod v=e_q=(\det C_{e_p})^q$. At zero in both coordinates every cofactor is nonzero by the powers $0,\ldots,r-2$. These are the hypotheses of the local elimination in [nodal-resolution.md](nodal-resolution.md). The sections and cokernel blocks in the unscaled bases have the following arrays, with unspecified interior entries zero:
$$
\begin{aligned}
 (s_i)_{00}&=1,&(s_i)_{j0}&=(-1/v)^j,&(s_i)_{0k}&=(-u)^k,\\
 (\kappa_s)_{00}&=s^{-p},&
 (\kappa_s)_{j0}&=s^{-p}(-s^{-p})^j,&
 (\kappa_s)_{0k}&=s^{-p}(-s)^k.
\end{aligned}
$$
The first row is in the line section bases of degrees $p,q$ and the second has $q,p$ entries along the two coordinates, respectively. The former follows by the same two recurrences using $X^r=1$, with the two residual equations $1-u(-v)^p=0$, $v-(-u)^q=0$. The latter follows by the fiber kernel in the unscaled columns and by the common scalar determination from powers $a+pb$, $1\le a\le p$, $1\le b\le q$, which omit only $p$ modulo $r$. All labels and the resolution deform with arbitrary marks exactly by the transverse argument of [cyclic-comparison.md](cyclic-comparison.md). In particular the two residual equations have independent differentials at each label.

## Single-side coordinates

Let $5\le A<q/2$, $c=q-A$, $a=pc+1$, $B=a-qA$. Use $W$ with $c$ component polynomials of degree $p$, whose top coefficient equals the preceding constant, allowing an extra free top for the first component. As before this is a limit of the cyclic inputs of degree $pc+1$. Denote input and output locally by $x,y$. For the first side use $X,Y$, for the reversed side $1/Y,X$ with $p,q$ interchanged. Both cyclic graphs are $y=x^p$. A physical scale $\rho$ on the second coordinate and the corresponding chart gluing are as in [graph-rows.md](graph-rows.md).

On the graph the normalization of the one-step bundle twisted down by degree $p$ has exact sequence
$$
             0\to\mathcal O(A)\to F_0\to\mathcal O^{pc}\to0 .
$$
Indeed the quotient calculation of (1) in [graph-rows.md](graph-rows.md) now uses $\pi(x)=x^p$, twist $q$ and marked polynomial of degree $r$, giving $\pi_*\mathcal O(p+pq-r)=\mathcal O^p$ in each component. The graph vector $R_{0,j}=(-y)^{j+1}$ is unchanged. On cyclic marks a basis of the maps from the degree-$p$ line with gluing $u$ consists of $y^\ell R(y)$ for $1\le\ell<A$ and
$$
\begin{aligned}
 f_{d,j}&=b_j(t^d-y^q t^{d-1}), &1\le d<p,\\
 f_{0,j}&=\sum_{h=0}^{j+1}(-y)^h b_{j-h}
               - e_q\sum_{h=j+A+1}^{q}(-y)^h t^{-1}b_{j+q-h},
                  & -1\le j<c,\\
 t&=-u/l_0,\qquad b_j=t^{-pj}.
\end{aligned}                                                       \tag{1}
$$
Here $l_0$ is the line gluing in the output coordinate. For the check, write the coefficient in bidegree $d,h$ with $0\le d\le p$, $0\le h\le q$. Interior coefficients vanish and the boundary recurrences are $v_{d,q}=-v_{d-1,0}$ and $v_{0,h}=-v_{p,h-1}$. These give (1) exactly as for equal degrees. The line twist has $h^1=0$ since the Euler characteristic is $A$.

The first component at the node of a row $\alpha:F\to U$ is a covector $\gamma$ on $W$. Its composition with the primary section has scalar $N(t)$ obtained by replacing the coordinate functionals at $w_{d,j}$ by $t^{-pj+d}$, including $t^p$ for the free top. This is injective in $\alpha$ by spanning at zero. The space of $N$ consists of all Laurent polynomials supported on
$$
                            -p(c-1)+q,\ldots,p-1 .                 \tag{2}
$$
Indeed reading the $q$ components at zero gives possible exponents from $-p(c-1)+q-1$ through $p$. The extremes are removed by comparing the ratio $-e_q(-y)^A$ of the two extreme coefficients of (1) with the first component multiplier $1+l_0^{-q}yt^{-q}$. Equality in the resulting bound $pc-q$ follows from $q(A-1)-1$ independent reverse maps on the graph as before, and Riemann–Roch. These Hom dimensions persist locally along the graph. The residue formula for a single power $-pj+d$ is (4) of [graph-rows.md](graph-rows.md) with $Y^{qd}$ in place of $Y^{md}$. In fact the telescoping identity there now reads
$$
         f_{0,j}+y f_{0,j-1}+
                \sum_{d=1}^{p-1} y^{q(p-d)+1} f_{d,j}
                                  =(1-y^r)b_j .
$$

On the graph let $\Lambda_z$ take the $p$ coordinates $\sum_j(-z)^j\gamma_{d,j}$ for $0\le d<p$, where $j$ runs from zero through $c-1$. The graph computation after (9) of [graph-rows.md](graph-rows.md) still gives the factorization of $\alpha(y)R(z)$ through just these $p$ values. There are $q$ target components and $p$ entries in each quotient block. The induction there uses only the cyclic gluing and the shift of the first entry, so no equality between $p,q$ is needed.

## The opposite graph

For $x=y^{-q}$ with general $y$ the consecutive-moments lemma of [opposite-graph.md](opposite-graph.md) holds with $T$ moments in place of $m+1$ whenever
$$
                   (p+q+T+1) A\le r-2q .                         \tag{3}
$$
In particular for a finite list of line parameters the $A$ independent coordinates can be chosen so the tested ordinary matrices contain the stacks $((l_0/u)^j1_A)_{0\le j<T}$ after choosing individual column bases.

Here are the substitutions in that proof. The section polynomials have degree $q$ and
$$
                \sum_{d=0}^p y^{q(p-d)}p_{d,j}(y)=Z(y)q_j(y),
                       \qquad \deg q_j\le q-1 .
$$
Use $Z=1+y^r$ plus terms in degrees $q+1,\ldots,pq-q$. In the list $B$ use $q$ for the shift length and $p-1$ for the final internal index. Thus $B_{-i}=-v_{p-1,q-i}$ for $A<i<q$. The recurrence for $v'$ is (3) there with $p$ coordinates per component, $q$ entries of $B$ in each sum and
$$
                        K_{d,k}=z_{q(p-d+1)-k}.
$$
The free controls are still $s_1,\ldots,s_A$. For $b=q+T+1$ blocks the zero-endpoint path gives the same identity (4) there with $(-w)^p$, $(-1)^{p-d}w^{p-d+1}$ and $0\le k<q$. Use $w=x^q$ and the residue classes modulo $q$. The polynomial $C$ has degree at most $q(b-1)+A-1$ and
$$
               S=1-(-1)^p x^{pq+1}
                        -\sum_{d,k}(-1)^{p-d}K_{d,k}x^{q(p-d+1)-k}.
$$
Only residues $0,\ldots,A-1$ occur in $SC$, giving at most $(p+b)A$ terms. The same Vandermonde choice gives a nonzero root of multiplicity at least $r-2q$, proving independence by (3). For the row extraction use $q$ components in the cyclic target, $q-1$ ordinary annihilation conditions and the positive-summand matching in the first component. Choose $\Gamma$ vanishing on $J$ and the blocks through $P^{q+T-2}I$, and use $\Gamma P^d$ through $d=T-1$. The proof of the simultaneous isomorphisms uses independence through $P^{q+T}I$, which is exactly the length $b$ just proved.
