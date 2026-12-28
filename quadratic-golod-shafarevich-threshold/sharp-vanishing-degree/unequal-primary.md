# The unequal-degree primary columns

**Theorem.** In characteristic zero, under the hypotheses (1) and the two interval length assumptions of [unequal-separation.md](unequal-separation.md), the general smooth small comparison for the indicated slopes
$$
                     p+1/(q-A),\qquad q+1/(p-A')
$$
has injective derivative. The order of the two slopes in this statement is as in that reduction, with $p-q=\pm1$.

We prove the primary test of the reduction using $g_0(Y)=Y$. All calculations use the same physical endomorphism on the two sides. In the formulas below order estimates are formal at $h=1/l=0$. By a leading power of the labels we mean the initial coefficient after multiplication by a power of $h$ and a nonzero scalar independent of the label.

## The primary rows

Put $s=p-q$, let $v$ be the coordinate on the $r$ labels with $v^r=e_q$, and $u=e_p v^{-p}$ as in [unequal-graph.md](unequal-graph.md). Write $t=-hu$, $t'=-hv$. For the blocks $j,j'$ the rows have the common label factors
$$
            (t^{-p})^j(t'^{-q})^{j'}\ \propto\ v^{q(s j-j')}.
$$
Thus the row span contains an interval of at least 199 consecutive translates by powers of $v^q$ of each expression
$$
                 X_{d,e}=A_d(t')^e-t^d B_e,\qquad
                         0\le d<p,\quad 0\le e<q,                   \tag{1}
$$
where $A_d$ denotes multiplication by a scalar function, so the first term means $A_d\cdot(t')^e$. Here $A_d,B_e$ are the left and right varied factors. We have absorbed the two constant nonzero pole normalization scalars into these functions. In fact each side uses at least 100 consecutive blocks. We use only translates in an interval with one element removed at each end when taking differences.

Here are the estimates to be used. Write $\lambda_L,\lambda_R$ for nonzero constant multiples of $v^q,v^{s q}$ respectively. There are functions $C_L,C_R$ of $h$ and the label with nonzero initial coefficients of order zero, independent of $d,e$, and nonzero constants $a_L,a_R$, such that, putting
$$
     \Phi_L=a_L h^{-s}v^{s(p+q)},\qquad
     \Phi_R=a_R h^s v^{s-q},
$$
one has
$$
\begin{aligned}
 A_d&=C_L\lambda_L^d(1+\Phi_L)+O(h^{d-3}),\\
 B_e&=C_R\lambda_R^e(1+\Phi_R)+O(h^{e-3}).                          \tag{2}
\end{aligned}
$$
The first holds for $2\le d\le p-2$, omitting $d=p-2$ for $s=-1$. The second holds for $2\le e\le q-2$, omitting $e=q-2$ for $s=1$. At the last index of the side with more internal row indices,
$$
\begin{array}{ll}
 A_q=C_L\lambda_L^q+O(h^{q-3}) & (s=1),\\
 B_{q-1}=C_R\lambda_R^{q-1}+O(h^{q-4}) & (s=-1).
\end{array}                                                        \tag{3}
$$
In the interior $10\le d\le p-10$, $10\le e\le q-10$, the orders and leading powers are
$$
\begin{array}{c|cc|cc}
 &\operatorname{ord} A_d&\text{power of }v&
   \operatorname{ord} B_e&\text{power of }v\\ \hline
 s=1 &-1&q(d+1)+1&0&qe\\
 s=-1&0&q(d-1)+2&-1&-qe-q-1 .
\end{array}                                                        \tag{4}
$$

## Verifying the estimates

Use the uniform residues of [unequal-separation.md](unequal-separation.md), averaging over the pole coordinate $Y\in\mu_r$ instead of summing. The common output $Y$ and the point weights give the factors $Y^{1-p}$ on the left and $1$ on the right. On a left primary section at zero the $j$-th input component evaluated at $Y^{-q}$ is $t^{-pj}P_p(tY^{-q})$. On the right it is $(t')^{-qj'}P_q(t'Y^{-p})$. Write
$$
   W_L=P_p(-Y/v)P_q(-uY^p),\qquad
   W_R=P_q(-1/(Yu))P_p(-1/(Y^qv)).
$$
These are the target component-zero cokernel entries times the two section factors, with the point weights removed. This follows from the arrays in [unequal-graph.md](unequal-graph.md). Both are of the form (1) in [odd-moments.md](odd-moments.md), interchanging $p,q$ on the left.

For the $b$-th term of $P_p(tY^{-q})$, put $D=d-b$. Its left component-zero contribution, up to a fixed nonzero scalar, is
$$
 t^b\ \operatorname{avg}_Y Y^{qD+1-p} W_L
         \left(1+h^q t^{-pJ}Y^{1+s p-J}\right),
            \qquad J=\lceil(q-d)/p\rceil .                          \tag{5}
$$
Indeed the extra power in the component-zero row descends by $q$ in the Laurent variable, wrapping the internal index by $pJ$. The residue contributes $Y^{q(-q+pJ)}$, with $q^2\equiv-s p\bmod r$, and the extra multiplier supplies $h^qY$. Similarly on the right, for $E=e-b$, the contribution is
$$
 (t')^b\ \operatorname{avg}_Y Y^{pE} W_R
           \left(1+h^p(t')^{-qJ'}Y^{1-s q-J'}\right),
           \qquad J'=\lceil(p-e)/q\rceil .                          \tag{6}
$$

For (2) both wraps are one. The first term of (5) selects exponent
$$
                    r-qD-1+p=p(q+1-D)+sD
$$
of $P_p(z)P_q(-z^p)$ with $z=-Y/v$, and the second subtracts $s p$ from this exponent. For $2\le D\le p-2$ both are in the interior ranges of the Fourier identity. Their coefficients there differ by a sign. The first term therefore gives a geometric progression in $D$ of ratio $\lambda_L=-(-1/v)^{-q}$. The second is the first times
$$
             -h^q t^{-p}(-1/v)^{-s p}=\Phi_L.
$$
The first term of (6) selects exponent $pE=qE+sE$ at $z=-1/(Yu)$ and the second subtracts $s q$. For $2\le E\le q-2$ the same argument gives ratio $\lambda_R=-(-1/u)^p$ and relative factor
$$
              -h^p(t')^{-q}(-1/u)^{-s q}=\Phi_R .
$$
Here $p^2\equiv s q\bmod r$ and $(-u)^q=v$. Including the factors $t^b,(t')^b$ and summing these progressions into geometric series creates the common factors $C_L,C_R$. One can extend the series to infinity since the terms with $b>d-2$ or $b>e-2$ affect only the indicated errors. For (3) the wrap is zero, the second term is of positive order $q$ or $p$, and the first Fourier rule still holds at the one additional top index. Reading the constant terms in the two series gives (4).

We bound the other target components explicitly. Use $m,w,i$ for $p,q,d$ on the left, and $q,p,e$ on the right. For component $1\le k<w$ put $I=[k>i]$. A coefficient of index $b$ in the primary input factor contributes order $b+k-m I$. Its pole power must satisfy
$$
        w(i-b)-(m+w)k+c_0-I\equiv0\bmod r,
                            \qquad c_0\in\{0,1-m\}.                \tag{7}
$$
Indeed on the left the internal residue index is $d-k+p I$, giving $Y^{q(d-k)-I}$, and the cokernel multiplies by $Y^{-p k}$. The remaining product of the section and boundary entry is $1-(-uY^p)^{q+1}$, with exponents $0,p-1$. Combining with $Y^{1-p}$ gives the two offsets. On the right the product is $1-(-1/(Y^q v))^{p+1}$ with exponents $0,1-q$, and the same formula results.

For completeness write $D=i-b$ and the left side of (7) as $-jr$. The range $-m\le D<m$, $1\le k<w$ gives $j=0,1,2$. Modulo $w$ we have $(m-w)k\equiv j+c_0-I$.
If $m=w+1$, then $c_0\equiv0$. For $I=0$ we get $k=j$ and $D=( (m+w)k-c_0-jr)/w<0$. For $I=1$ the only possibilities are $j=0,k=w-1$ giving $D\ge k$, or $j=2,k=1$ giving $D<-m$, both impossible.
If $m=w-1$, $c_0\equiv0$ or $2$. For $I=0$ one has $k\ge w-4$ and $k-D\ge-2$. For $I=1$, $j=0$ forces $D\ge k$. For $j=2$, $k=w-1$ or $w-3$ and $D\le0$. For $j=1$ the only possible choice is $c_0=1-m,k=w-2$, giving $D=w-3$ and $i=m-2$. Thus apart from this single omitted index the order is at least $i-3$. This proves (2)–(4). The same bound $O(h^{-3})$ on the entire varied factor applies at indices zero and one whenever the wrap in (5) or (6) is one, and at index two when the exceptional case is absent.

## Extracting all label powers

In the next calculations every row addition uses scalar coefficients and at most one shift in either direction by $v^q$. Multiplication by such shifts is allowed by the common translates of (1). The same calculations therefore remain available for at least 197 consecutive translates of every resulting row.

First take $20\le d\le p-20$. For $s=1$ take $1\le e\le q-4$, and for $s=-1$ take $0\le e\le q-3$. If $e<2$, (1) already has initial coefficient from the left term by the last bound above. Otherwise use
$$
                          X_{d,e}-\lambda_R^{-1} X_{d,e+1}.
$$
By (2) the right term now contributes only $O(h^{d+e-3})$. The second left term is of strictly higher order than the first. By (4) we get all the powers
$$
        q(d+1)+1+e\quad(s=1),\qquad q(d-1)+2+e\quad(s=-1).           \tag{8}
$$

For $s=1$, taking $d=0,1,2$ and $20\le e\le q-20$ directly in (1) gives the right leading powers $qe-pd$. For $s=-1$, using $d=1$ in that range gives $-qe-q-1-p$, congruent to $q(p-e-2)+1$ modulo $r$.

It remains to handle the boundary on the side with the extra internal index. For $s=1$ take $20\le e\le q-20$ and use
$$
        X_{q-1,e}-\lambda_L^{-1}X_{q,e}
                   -\lambda_L^{-1}(\Phi_L/t')X_{q,e+1}.            \tag{9}
$$
The multiplier $\lambda_L^{-1}\Phi_L/t'$ is a nonzero constant times $h^{-2}v^q$. By (2)–(3) the left remainder is $O(h^{e+q-4})$. The three right summands have orders $q-1,q,q-2$ respectively. Thus the last supplies power $q-pq+q(e+1)$, congruent to $q(e+2)+1$ modulo $r$.

For $s=-1$ take $20\le d\le p-20$ and use
$$
        X_{d,q-2}-\lambda_R^{-1}X_{d,q-1}
                     -\lambda_R^{-1}\Phi_R t X_{d-1,q-1}.           \tag{10}
$$
Now $\lambda_R^{-1}\Phi_R t$ is a nonzero constant times $v^{-q}$. The right remainder is $O(h^{d+q-5})$. The first left term has order $q-2$, earlier than the other two. Its power is $qd$.

To check coverage write the powers as $qk+b$, $0\le b<q$. For $s=1$, (8) gives $2\le b\le q-3$, the small $d$ right terms give $b=0,q-1,q-2$, and (9) gives $b=1$. For $s=-1$, (8) gives $2\le b\le q-1$, the small $d$ term gives $b=1$, and (10) gives $b=0$. For every residue the available block indices $k$ contain the common integer interval $[25,p-25]$ before translates. Adding the 197 consecutive translates gives at least $p+1$ common consecutive block indices. Their powers cover all $r=pq+1$ residues. Hence the leading rows span by Fourier inversion on the $r$ labels, so the primary test holds over the function field. The reduction proves the theorem.
