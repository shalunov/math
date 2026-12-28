# Projected residue formulas used by the small odd cases

We give explicit matrix formulas including the signs of the two contributions. Use disjoint cyclic lists $X_s=s$, $\rho Y_s=\rho s^p$ for $s^r=1$. The limiting value of $\rho$ is one. Use the cyclic line labels $u^r=-1$, $v=(-u)^q$, so $u=(-v)^{-p}$. Write $h=1/l$, $t=-hu$, $t'=-hv$, $P_d(z)=\sum_{a=0}^d z^a$. The ordinary evaluation in block $j$ at internal index $d$ is
$$
                         t^{-pj+d},\qquad (t')^{-qj+d}
$$
respectively. The physical endomorphism uses interior polynomials $g_h$, including $g_0$ multiplying evaluation at zero. In the leading coefficient in the scalar of $g_0$, a primary-primary column uses only that term. In a left high column the right varied term disappears since the ordinary left composition is zero. For the rank test on a particular left chain take nonzero outputs only at the first $A-1$ of the chosen points, apart from the term at zero, and choose the left high basis by interpolation there. The right value constraints remain imposed, including for the zero outputs.

Use $x\in\mu_r$ as the pole on the side being evaluated. For the left side put $y=x^p$, let $z$ be zero or the selected high point and define
$$
\begin{aligned}
 W_0&=P_p(-x/v),& W_1&=1+u y,\\
 S&=P_q(-u y)(1+u z^p)+(1+v y^q)\sum_{b=1}^{p-1}(-z/v)^b,&
 F&=g(x)x^{-p} S .
\end{aligned}
$$
For the right side only $z=0$ is needed. Use $y=x^{-q}$ and
$$
 W_0=P_q(-1/(x u)),\qquad W_1=1+(-1)^q u^{-q} y,\qquad
 S=P_p(-y/v),\qquad F=g(x)x^{-1}S .
$$
These follow by evaluating the cyclic kernel section and pairing the ordinary side's generator with the fiber cokernel block in [unequal-graph.md](unequal-graph.md). After removing the point weight, the resulting target components are $W_0$ and $(-x^{-p})^kW_1$ on the left or $(-x^{-q})^kW_1$ on the right. In fact the point weight is $s^{-p}$ and the pair indices of the two poles are $s=x$ and $s=x^{-q}$.

Use $(m,w,\tau)=(p,q,t)$ on the left and $(q,p,t')$ on the right. In the primary case multiply $F$ by $P_m(\tau x^{-w})$ and put $b=\tau^{-m}$. In the high case multiply $F$ by $x-z$ and put $b=-z$. These are the evaluations in block zero of the primary input at zero and the vector $R(z)$, with block multiplier $b$ in successive blocks. Form
$$
                  C_a(i)=\sum_{x\in\mu_r} x^i F W_a,\qquad a=0,1 .
$$
For an internal row $d$, put $j_k=\lceil(k-d)/m\rceil$, $d_k=d-k+m j_k$. Its varied value on block zero is
$$
 C_0(wd)+\sum_{k=1}^{w-1} h^k b^{j_k} C_1(wd_k-mk)
                         +h^w b^{j_w} C_0(wd_w+1).                \tag{2}
$$
On block $j$ multiply this by $b^j$. This is just the residue of the monomial row power $-mj+d$ and its shifts. Indeed the interior target components supply $(-h)^k$ and the shifts by $-k$ in that power, while the second term in component zero supplies $h^w x$ and the shift by $-w$. The sign $(-1)^k$ cancels that in the target entry above.

Let $M,N$ be the resulting varied and ordinary values after the linear combinations specified by the lifted left rows. Write $M',N'$ for the right counterparts after projection. The leading primary columns are
$$
                      M\otimes N'+N\otimes M'
$$
with matching labels. The plus sign here is essential. In the difference in the original comparison, clearing by $1-\rho^r$ gives factor $-1$ on the left pole with denominator $1-\rho^{-r}$ and $1$ on the right pole with denominator $1-\rho^r$. We have removed a common sign. For the high columns use just $M\otimes N'$ at the indicated point.

