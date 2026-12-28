# Separating the label columns by two collisions

We finish the theorem of [cyclic-comparison.md](cyclic-comparison.md), retaining all its notation. Take $m\ge7$, $r=m^2+1$, characteristic prime to $mr$, and $l$ general. All calculations can first use an indeterminate $l$. Fix a primitive $r$-th root $\xi$. The two selected collision coordinates are
$$
                             \mathcal Y=\{1,\xi\}.
$$

## The leading derivative

For a formal parameter $\delta$ keep $x_s=s$. For each $Y\in\mu_r$ the second coordinate equal to $Y$ in the special fiber has index $t_0=Y^{-m}$. Replace $y_{t_0}$ by $Y+\delta^2$ at the two selected coordinates and by $Y+\delta$ elsewhere. The ordinary kernel and test bases lift by [the first part](cyclic-comparison.md). Take the **one** endomorphism $T$ of the section space of $L$ that sends a polynomial $a(z)$ to $z a(0)$.

On disjoint data, the tested small derivative on label $i$ is
$$
              M_i^F\otimes N_i^G - N_i^F\otimes M_i^G .          \tag{1}
$$
For instance $N_i^F(\alpha)$ is the scalar of $\alpha f_i$ in the basis $a_u$, and
$$
       M_i^F(\alpha)=
       \sum_s x_s s_i(0,y_s)\,
          \big(\alpha(x_s)f_i(0)\big)^t\kappa_s b_v(y_s).
                                                                  \tag{2}
$$
Indeed the varied contraction evaluates at zero in the first section coordinate and multiplies by $x_s$. The ordinary right composition gives $b_v(y_s)N_i^G$. The reversed expression for $M_i^G$ uses $y_s s_i(x_s,0)$ and $\kappa_s^t a_u(x_s)$. This is the same kernel and cokernel calculation as in [fourteen.md](fourteen.md), applied after the perturbation. Here $\kappa$ denotes the full functional, with its nonzero point weights. The choices of $N_i^F,N_i^G$ specialize regularly by reading compositions at the node.

Multiply (1) by $\delta^2$ and specialize. The only contributions in (2) are at $s=Y$ for $Y\in\mathcal Y$, from the pole of $\alpha$ at $y_{t_0}$. On the reversed side they are at $s=t_0$, from the pole of $\beta$ at $x_Y$. The regularized residues are exactly (8) of [the first part](cyclic-comparison.md) up to nonzero factors depending on the point. Indeed on the total family multiplication by the moving local parameter of each simple pole makes the map regular, so its leading coefficient on the colliding section is computed by the special residue. The sign of the displacement, the conversion from $1-z^r$ to a local parameter and the point weight in (3) there are all nonzero. We keep separate such constants on each side. The argument works for any of their values.

Write $t=-u/l$, $t'=-v/l$. On the rows indexed by $(h,d)$ in (6) of the first part the ordinary columns are $t^{mh+d}$ and $(t')^{mh+d}$, respectively. We now give the leading $M$ columns at $Y$.

## Two geometric progressions in each block of rows

First take the left side with variable $v=\varepsilon u^m$. Put
$$
       q=Y^m/t,\qquad \lambda=-Y^{-m}/u,\qquad
       a_Y=\lambda/q=Y^{-2m}/l,\qquad H=1+\varepsilon v^{-m}Y^m .
$$
If $h_k$ are the entries of $\kappa_Y b_v(Y^m)$ with its common point factor omitted, then $h_k=H(-Y^{-m})^k$ for $1\le k<m$. Also
$$
     h_0(1+\varepsilon Y u^{-m})=-H\sum_{k=1}^{m-1}\lambda^k     \tag{3}
$$
by the right kernel property at $Y$. The letter $h_0$ here is a component, distinct from the row-block index $h$.

For the monomial row $p=mh+d$ in (6) of the first part, the $k$-th component of (5) there has coefficient $(-l)^{-k}$ at exponent $p-k$ for $1\le k<m$. The zeroth has coefficients $1,l^{-m}Y$ at exponents $p,p-m$. For a single exponent $p-k=-mj+b$ with $0\le b<m$, (8) acts on $f_i(0)$ by the factor
$$
        Y^{mb} t^{-mj}\, P_m(tY^{-m})
             = t^{p-k} q^b P_m(tY^{-m}),\qquad
                   P_m(z)=1+z+\cdots+z^m .
$$
This uses $E_j(Y^{-m})f_i(0)=t^{-mj}P_m(tY^{-m})$, immediate from (4). After the scalar coefficient $(-l)^{-k}$ the power $t^{-k}$ contributes $u^{-k}$. Since $b=d-k+m[k>d]$ for $0\le k<m$, the two terms of component zero have the same $b=d$. Consequently (2) and (3) give, up to the nonzero point factor,
$$
 (t^m)^h\,Y^{md}\,P_m(tY^{-m})\,s_i(0,Y^m)\,H\,
 \left[A_d(1-q^m)+A_{m-1} q^m-\sum_{k=1}^{m-1}\lambda^k\right],
\qquad A_d=\sum_{k=1}^d a_Y^k .                                \tag{4}
$$
Since $A_d=a_Y(1-a_Y^d)/(1-a_Y)$, the dependence on $d$ is in the span of the two geometric sequences with ratios
$$
                      Y^m,\qquad l^{-1}Y^{-m}.                   \tag{5}
$$
The coefficient of the second sequence is a nonzero point-dependent multiple of $(t^m)^h W_Y(v)$, with
$$
                  W_Y(v)=P_m(tY^{-m})\,s_i(0,Y^m)\,H(1-q^m).
$$
The four ratios from the two values of $Y$ are distinct.

For the reversed calculation replace $t,u,v$ by $t',v,\tilde v$, where $\tilde v=\varepsilon v^m=u^{-1}$. The collision still has the input coordinate $Y^{-m}$ for the reversed section calculation, since the auxiliary input uses $1/y$ and the reversed modification at $x_Y$ has $y_Y=Y^m$ in the special fiber. The components of $\kappa_{t_0}^t a_u(Y^{-m})$ in positions $1\le k<m$ are $(-Y^{-m})^k$ times $H'=1+\varepsilon u^{-m}Y^{-m}$. Its component zero satisfies the reversed (3). Thus (4) holds with $s_i(Y^{-m},0)$ in place of $s_i(0,Y^m)$ and $H'$ in place of $H$. In particular the **same four ratios** (5) work.

## The two coefficient weights

For each $Y$ write
$$
        c_Y=-\varepsilon Y^{-m},\quad e_Y=c_Y/l,\quad
        b_Y=l^m/Y,\quad d_Y=(Yc_Y)^{-1}.
$$
We use $v^r=1$, $\lambda=c_Yv^m$, $\lambda^m=Y/v$, $q^m=b_Y/v$ and $tY^{-m}=e_Y v^{-m}$. By (2) of the first part $s_i(0,Y^m)=P_m(\lambda^{-1})$, and $H=1-\lambda^{-1}$. Therefore on the label set
$$
 W_Y(v)= v^{1-m}\,
       \frac{(v^{m-1}-e_Y^{m+1})(v^{m-1}-d_Y)(v-b_Y)}
            {v^m-e_Y}.                                          \tag{6}
$$
Indeed $P_m(e_Y v^{-m})=(v^m-e_Y^{m+1}v)/(v^m-e_Y)$ by $v^{m^2}=v^{-1}$. In the reversed expression use $\lambda'=-Y^{-m}/v=c_Y\tilde v^m$. Now $s_i(Y^{-m},0)=P_m(\lambda')$ and $H'=1-\lambda'$. Their product differs from the corresponding forward product by the factor $-(\lambda')^{m+1}=-Yc_Y\tilde v^{m-1}$. This identity also holds at zeros. Thus the reversed weight has (6) in variable $\tilde v$ up to a common nonzero monomial and nonzero point constants.

Set
$$
     P_Y(V)=(V^{m-1}-e_Y^{m+1})(V^{m-1}-d_Y)(V-b_Y),\qquad
     D_Y(V)=V^m-e_Y .
$$
The two polynomials $P_1D_\xi$ and $P_\xi D_1$ of degree $3m-1$ are coprime over the field with $l$ indeterminate. To check this, the valuations at $l=0$ of the roots of the three displayed factors of $P_Y$ and the factor $D_Y$ are, respectively,
$$
              -(m+1)/(m-1),\quad0,\quad m,\quad -1/m .
$$
They are distinct. Within each group the constants for $Y=1,\xi$ differ. For the first factor this uses $r\nmid m(m+1)$, for the second $r\nmid(m-1)$, and the others follow from primitivity. In particular the two weights never vanish together, and all denominators are nonzero at all labels.

## The rank argument

Suppose a linear combination with coefficients $\gamma_i$ of the regularized columns of (1) vanishes. Let $Q(Z)$ be the monic polynomial with the four roots (5). Within each right block $h'$ take the row combinations with coefficient polynomials $Z^jQ(Z)$ for $0\le j\le m-5$, using the coefficient of $Z^d$ at position $d$. This kills the second term of (1) for all labels. In each left block $h$ take the functional selecting the coefficient of the second ratio for either chosen $Y$, zero on the other three ratios. These exist by Vandermonde independence. Since $t^m=v/l^m$, we obtain
$$
          \sum_i\gamma_i Q(t'_i) W_Y(v_i)\, v_i^{h+mh'+j}=0
                  \qquad(Y=1,\xi).                               \tag{7}
$$
Here $3-m\le h,h'\le0$. The exponents contain a consecutive interval of length
$$
                      L=m(m-3)+2m-7=m^2-m-7 .
$$
Indeed $h+j$ covers an interval of length $2m-7\ge m$.

On the $r$-th roots of unity a vector with vanishing moments on this consecutive interval is the evaluation of a polynomial of degree at most $r-L-1=m+7$ times a fixed Laurent monomial common to both vectors. This follows by the geometric-series sum, or by the invertibility of the Fourier matrix. Thus the two vectors $\gamma_i Q(t'_i)W_Y(v_i)$ are such evaluations with polynomials $R_1,R_\xi$. By (6),
$$
                        R_1 P_\xi D_1=R_\xi P_1 D_\xi
$$
at every label. The degree is at most $4m+6<r$, so this is a polynomial identity. Coprimality and $3m-1>m+7$ force both polynomials to vanish. Consequently $\gamma_i Q(t'_i)=0$ for every $i$.

Interchange the two sides of the row selection. The reversed ordinary parameter on the other side is now $t=-1/(l\tilde v)$, so the exponents are $h-mh'-j$ instead. They again contain a consecutive interval of length $L$. The common monomial in the reversed weights has no effect. The identical proof gives $\gamma_i Q(t_i)=0$ for every $i$.

As $l$ is general, simultaneous vanishing of these two evaluations would require $u=-Y^{-m}$ and $v=-Z^{-m}$ for $Y,Z\in\{1,\xi\}$. If $m$ is even, $r$ is odd and in characteristic prime to $m$ the negative of an $r$-th root is not an $r$-th root. If $m$ is odd then the characteristic is prime to the even $r$. The first equation gives $v=Y$, and $Y=-Z^{-m}$ would say that one of $1,\xi,\xi^m,\xi^{m+1}$ equals $-1$. This is impossible since $m+1<r/2$. Hence every $\gamma_i$ vanishes.

## Passage to the comparison

The regularized derivative has full column rank. It follows that the derivative before regularization has full column rank on the generic fiber of the disjoint perturbation. The ordinary kernel dimension there is exactly $r$ by (1) in [cyclic-comparison.md](cyclic-comparison.md) and its cohomology checks. The auxiliary input evaluation matrices with gluing parameter zero are limits of the matrices of honest cyclic bundles with the same section dimensions. In that direction and on smoothing the nodal curve use the open rank of the doubled matrix in [comparison.md](comparison.md). The one-step section dimensions are constant locally by the vanishings already verified. On general smooth data the usual comparison has ordinary kernel dimension $r$, since $a/c=m+1/(m-1)$ is admissible and $m<2m-r c/a<r/m$. Thus the doubled rank proves injectivity there. This proves the uniform small comparison, using a single homogeneous first-order perturbation.
