# A tridiagonal primary test

Work in characteristic zero with $m\ge7$, $A\ge2$, $m\ge3A$, $c=m-A$, $a=mc+1$, $r=m^2+1$, $B=a-mA$, $K=m-3A$. The rows in [graph-rows.md](graph-rows.md) work in this range. Indeed their section, residue and transverse derivative arguments use $A\ge2$, $c\ge2$, $c+A=m$, and enough coefficient positions to interpolate $A-1$ high points after dividing by $E$. The latter needs $c-A\ge A-1$, which holds here.

This note verifies the **left high** and **primary** ranks of [graph-separation.md](graph-separation.md). The right high rank is a separate requirement. Write $h=1/l$, taking $h$ general nonzero. Change the free output of the endomorphism (1) of the separation proof to
$$
                  g_0(Y)=Y^{m-1}-h^m Y^{m+1}+\epsilon Y,            \tag{1}
$$
where $\epsilon$ is an independent scalar and may be zero when $m$ is even. These are all interior terms. As there, the coefficient of $g_0$ in the endomorphism can be taken general, so the primary test need use only evaluation at zero with output (1).

## Using one more row

On each side at the cyclic limit let $E(T)=\prod_{i=1}^{A-1}(T+q_i)$ as in (6) of the row calculation. Use $Z_*(T)=\prod_{i=1}^{A-1}(T+z_i)$ for the factors from the high points in the appropriate coordinate. Use the $m$ rows with coefficient polynomial $C(T)=Z_*(T) E(T)$ at indices $d=0,\ldots,m-1$. Here $T=t^{-m}$ with $t=-u/l$ on the left and $t=-v/l$ on the right at the collision. Degree $2A-2$ is permitted since $c-2\ge2A-2$.

There is an additional limiting row with index zero and coefficient polynomial $C(T)/T$ on sending a single $q_i$ to zero. Indeed take $Z_*(T)D(T)$, $\deg D\le A-1$, in this index. The equations from the transverse derivative are
$$
       \sum_i q_i^\ell(1-h^m q_i^2) Z_*(-q_i)D(-q_i)=0,
                          \qquad 1\le\ell\le A-2 .
$$
When $q_1$ goes to zero its coefficients vanish. The remaining $A-2$ values of $D$ are forced separately to vanish by Vandermonde, all other parameters being general. The rank stays constant, so this row lifts as a limit. The high-point conditions are already applied by multiplication by $Z_*$.

Use uniform simple collision rates proportional to $Y$, as at the end of the separation proof. These leading matrices are available as limits for arbitrary nonzero $q_i$ by the free coefficient of $Y$ in the transverse variation. The $q_1$ specialization can therefore be taken afterwards. For the ordinary and varied primary columns, dependence on the block polynomial is exactly its value at $t^{-m}$, by (4) of [collision-separation.md](collision-separation.md). Remove the nonzero common label factors from the $C$ values on the two sides. Thus the additional row gives precisely $t^m$ times the index-zero row, including the varied factor. This statement concerns the evaluation-at-zero term in (1).

In particular, in the separate **left high** calculation we can use the ordinary right powers $v^e$, $0\le e\le m$. With the left high powers (7) of the separation proof the products have exponents $md+e$ for $0\le d<m$, $0\le e\le m$. They cover $0,\ldots,m^2$. This gives the left high rank also at $K=0$. The open rank conditions can be checked separately in the common irreducible family as in that proof.

## Fourier formulas

Write
$$
        U=(-u)^{-1},\qquad W=(-v)^{-1},\qquad
        U^m=1/v,\quad W^m=u,\quad U=-W^{-m}.
$$
Use $W$ as the scalar label coordinate for the rest of this note. It runs over the $r$ distinct roots of $W^r=(-1)^r$. The ordinary entries at indices $d,e$ are
$$
                   (h/U)^d=(-h)^d W^{md},\qquad (h/W)^e .
$$
The left additional row gives the index-zero row times $W^{-1}$ after nonzero constant rescaling.

For an output monomial $Y^b$ denote by $A_d^b(U)$ the left varied coefficient. We omit a nonzero overall constant on each side separately, independent of the labels, indices and output. The right varied coefficient at $e$ is then
$$
                          W^m A_e^{b+m}(W).                        \tag{2}
$$
Here are details. The point weights are $s^{-m}$ by the Fourier calculation of the separation proof, and the conversion from the simple collision rate proportional to $Y$ to the numerator at $1-y^r$ contributes a constant on each side. At a pole $Y$ the left weight is $Y^{-m}$, the right weight $Y^{-1}$ since its pair index is $Y^{-m}$. For the reversed factor in (4) of the collision proof the section uses $P_m(\lambda')$ in place of $P_m((\lambda')^{-1})$, where $\lambda'=W Y^{-m}$ and $P_m(z)=1+z+\cdots+z^m$. Their ratio as a polynomial identity on nonzero arguments is $(\lambda')^m=W^m Y$. This proves (2), including at zeros.

For a direct coefficient computation put $X=Y^{-m}$, so $Y=X^m$, $s=UX$, and $\eta=h/U^2$. Introduce the Laurent polynomial
$$
 F_d(s)=P_m(\eta s)\sum_{k=1}^{m-1}
            \left(\eta^{k-m I}s^{2k-m I}-s^k\right),
                         \qquad I=[k>d].
$$
By the same formula (4) in the collision proof, $A_d^b$ is the average over $X\in\mu_r$ of
$$
              X^{m(b-m)-d}(1-s^{-m-1}) F_d(s).
$$
Indeed $Y^{md}=X^{-d}$, the two factors from the kernel section and the zeroth boundary entry multiply to $1-s^{-m-1}$, and the terms for $k>d$ acquire the wrap $(U/h)^m/Y$.

Write $F_d[p]=[s^p]F_d$. For $b=1,m+1,2m+1,m-1,2m-1$ respectively take
$$
         p=d-m-1,\quad d-m,\quad d-m+1,\quad d+m,\quad d+m+1 .
$$
These are $d-m(b-m)$ modulo $r$. No further congruent exponent occurs: the support of $(1-s^{-m-1})F_d$ is contained in $[1-2m,3m-2]$, and $r=m^2+1$ with $m\ge7$. Hence
$$
                  A_d^b(U)=U^p(F_d[p]-F_d[p+m+1]).                 \tag{3}
$$
For the first three entries $F_d[p]=0$ since the wrapped terms have degree at least $2d+2-m$ and the remaining terms have positive degree. For the last two $F_d[p+m+1]=0$ since the degree is at most $\max(2d+m,2m-1)$.

We give explicit identities to check the boundary cancellations. The coefficient at $p$ is
$$
 \sum_{k=1}^{m-1}\eta^{p-k}
       \big([0\le p-2k+m[k>d]\le m]-[0\le p-k\le m]\big).
$$
For $i=0,1,2$ this yields
$$
 F_d[d+i]=-\sum_{\substack{1\le j\le d-i\\j\equiv d+i\ (2)}}
           \eta^{(d+i-j)/2}
       +\sum_{\substack{d+i+2\le j\le m\\j\equiv d+i\ (2)}}
           \eta^{(d+i-j)/2}.                                      \tag{4}
$$
Indeed at $k\le d$ the surviving entries are negative for $2k>d+i$, and at $k>d$ positive for $k>d+i$, $2k\le d+i+m$. Set $j=2k-d-i$. For the two high entries,
$$
  F_d[d+m]=-\eta^m F_d[d+1],\qquad
  F_d[d+m+1]=-\eta^{m+1} F_d[d].                                  \tag{5}
$$
In the first identity the positive terms on the left have $k<d$, $2k\ge d$, the negative ones $k>d$, $2k<d+m$. They match the opposite signs on the right at index $k+1$ before the initial minus sign, with zero unused boundary entries. In the second the positive terms have $k\le d$, $2k\ge d+1$, the negative ones $k>d$, $2k<d+m+1$. They match the opposite signs at the same index.

## A one-sided tridiagonal matrix

First take $\epsilon=0$ in (1). By (3) and (5),
$$
                     A_d^{m-1}=h^m A_d^{m+1}.
$$
Thus the left varied entries vanish identically. By (2) the right entries are $W^m(A_e^{2m-1}(W)-h^m A_e^{2m+1}(W))$. Use (3) and (5) now with $\eta=h/W^2$. The expression is
$$
      h^m W^{e+1}\left(F_e[e+2]-\eta F_e[e]\right)
            = h^m\left(-[e<m-1] W^{e+1}
                              +[e\ge1] h W^{e-1}\right),           \tag{6}
$$
the last equality following by cancellation in (4). We may remove $h^m$. This is the desired tridiagonal system.

For even $m$ the tridiagonal system spans $1,W,\ldots,W^{m-1}$. For example its determinant in these coordinates satisfies the recurrence $\Delta_m=h\Delta_{m-2}$ with $\Delta_0=1$. Multiplication by the ordinary left entries thus supplies all powers from zero through $m^2-1$, and the additional left row supplies $W^{-1}$. These $r$ rows are independent on the $r$ labels.

## The remaining equations for odd m

Let $m=2L+1$. View a dependence in the label columns as a linear functional $\Gamma$ on the functions of $W$. The initial rows (6) multiply by each $W^{md}$, $0\le d<m$. Therefore
$$
 \Gamma(W^{md+k})=\begin{cases}
                h^{k/2} c_d& k\ \text{even},\\
                0& k\ \text{odd},
              \end{cases}
                \quad 0\le k<m,\qquad c_d=\Gamma(W^{md}) .
$$
This follows from the first row of (6) and the two-step recurrence. The additional left row, multiplying by $W^{-1}$, gives $c_0=0$ at $e=0$ and $\Gamma(W^{-1})=0$ at $e=1$. Hence $c_m=\Gamma(W^{m^2})=0$ also.

Use a combination of the right rows with coefficients $h^{-e/2}$ for even $e$, and zero for odd $e$. It annihilates (6) exactly. Thus when (1) is used, divide these combinations by $\epsilon$ before taking the limit to zero. It suffices to show that together with the initial rows they have full rank.

For the perturbing monomial $Y$, formulas (2)–(4) give
$$
\begin{aligned}
 A_d^1(U)&=\sum_{\substack{0\le j<m\\j\not\equiv d\ (2)}}
       \operatorname{sgn}(d-j)\,h^{(d-1-j)/2} U^{j-m},\\
 W^m A_e^{m+1}(W)&=\sum_{\substack{0\le k<m\\ k\equiv e\ (2)}}
       \operatorname{sgn}(e-k)\, h^{(e-k)/2} W^k ,
\end{aligned}
$$
where $\operatorname{sgn}(0)=0$. For the right varied term paired with the ordinary left row, applying $\Gamma$ after this combination gives zero, since the coefficient of $c_d$ up to a common factor is
$$
           \sum_{e,k\ \mathrm{even},\,0\le e,k<m}\operatorname{sgn}(e-k)=0.
$$
For the left varied term the combined ordinary right entry is $\sum_{e\ \mathrm{even}}h^{e/2} W^{-e}$. Since $U^{j-m}=(-1)^{j-m}W^{m(m-j)}$, each $e>0$ produces a power in block $m-j-1$ at odd position $m-e$. Only $e=0$ contributes. Thus
$$
    \sum_{\substack{0\le j<m\\j\not\equiv d\ (2)}}
        \operatorname{sgn}(d-j)\, h^{(d-1-j)/2}(-1)^{j-m} c_{m-j}=0
                                 \qquad(0\le d<m).
$$
Here $j=0$ contributes zero. The other $m-1$ columns are independent. Remove the nonzero row and column scalings, adjoining a square root of $h$ if needed. The rows of even $d$ separate every odd $j$ by subtracting successive even rows. For the positive even $j$, use the odd rows: successive differences separate $j=2,4,\ldots,2L-2$, and the first odd row then gives $j=2L$. This uses characteristic zero.

All $c_d$ vanish, so $\Gamma=0$ by the basis $1,W,\ldots,W^{m^2}$. The divided row combinations are available over the function field in $\epsilon$, proving the primary rank. Both parity calculations use the same physical perturbation on the two tensor factors as required in the comparison.
