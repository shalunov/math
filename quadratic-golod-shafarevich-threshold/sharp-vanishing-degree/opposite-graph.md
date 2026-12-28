# Consecutive moments on the opposite graph

This note proves a uniform interpolation lemma for one factor of the multi-column derivative. It is a local calculation for that comparison. It does not by itself give a vanishing theorem.

Work in characteristic zero, over an algebraically closed field. Let $m\ge 3A+3$, $A\ge 1$, $c=m-A$, $a=mc+1$, $r=m^2+1$. On the nodal cubic take the degree-$2m$ line $L$ of gluing $l\ne0$. Use the section space $W$ of [cyclic-comparison.md](cyclic-comparison.md) with $c$ components. In full, a vector has coordinates $v_{d,j}$ for $0\le d<m$, $0\le j<c$, and an additional coordinate $v_{0,-1}$. At $X$ its component $j$ is
$$
                   \sum_{d=0}^{m-1}X^d v_{d,j}+X^m v_{0,j-1}.
$$
For $r$ general nonzero $Y_s$ take $X_s=Y_s^{-m}$ and form the elementary modification $F$ of $W\otimes L$ at the $Y_s$ by these evaluations at the $X_s$. This is called the opposite graph because on reversing the pair and taking reciprocal input coordinate, the output is the $m$-th power of the input.

Let $U$ have splitting $(m+1,m,\ldots,m)$ with cyclic gluing of nonzero parameter $\eta$, and $P_i$ degree-$m$ lines of nonzero parameters $u_i$ in any given finite list. We allow the parameters to depend on the markings.

**Lemma.** Each $H_i=\operatorname{Hom}(P_i,F)$ has dimension $A$. Composition with $\alpha:F\to U$ gives a functional on $H_i$ by reading entry zero at the node, since $\operatorname{Hom}(P_i,U)$ has the cyclic generator with that entry one. There are $A(m+1)$ tests $\alpha$ such that in suitable bases of the separate $H_i$ their functional matrices are the vertical stacks
$$
                  ((l/u_i)^d\,1_A)_{0\le d\le m}.
$$
This applies simultaneously to the whole finite list. Also $\dim\operatorname{Hom}(F,U)=a-mA$.

## The endpoint relation on the normalization

Write $Z(y)=\prod_s(y-Y_s)$, allowing a nonzero scalar. Remove the common twist of degree $m$ on the normalization and call the resulting bundle $F_0$. It has rank $a$, degree $A$. A section in ambient coordinates consists of polynomials $p_{d,j}(y)$ of degree at most $m$, using $p_{m,j}=p_{0,j-1}$. Its two endpoint vectors $v,v'$ are the constant and degree-$m$ coefficients. The modification equations are precisely
$$
             \sum_{d=0}^{m}y^{m(m-d)}p_{d,j}(y)= Z(y)q_j(y),
                   \qquad \deg q_j\le m-1 .                         \tag{1}
$$

We will show that for general $Z$ the section space has dimension $a+A$ and can be parametrized linearly by $v\in W$ and $s\in k^A$ with
$$
        v'=P v+I s,\qquad
        [I,PI,\ldots,P^{2m+1}I]\text{ of full column rank}.          \tag{2}
$$
Here $P,I$ are matrices, with $I$ not assumed to be an identity. Both endpoint projections are surjective. Full column rank of the first $b$ blocks is independent of the choice of splitting and basis for the free parameters, since $P$ can only change by a map with image in $\operatorname{im} I$.

To prove these open conditions take
$$
          Z=1+y^r+\sum_{i=m+1}^{m^2-m} z_i y^i .
$$
The following coefficient calculation makes sense for every such polynomial, with (1) itself defining the linear system even at multiple roots. Write $q_{j,k}=[y^k]q_j$. Define a list
$$
     B_t=\begin{cases}
             v_{0,t-1} & 0\le t<c,\\
             s_i & t=-i,\quad 1\le i\le A,\\
             -v_{m-1,m-i} & t=-i,\quad A<i<m .
          \end{cases}
$$
Then $q_{j,k}=B_{j-k}$ for $0\le k<m$. Indeed the constant coefficient of (1) gives $q_{j,0}=v_{0,j-1}$. For $j\ge1$ the coefficients at $1,\ldots,m-1$ equal those at $m^2+1,\ldots,m^2+m-1$ for $j-1$, giving $q_{j,k}=q_{j-1,k-1}$ for $1\le k<m$. The coefficient at $m$ for $j\ge1$ gives $q_{j-1,m-1}=-v_{m-1,j}$. This leaves precisely $q_{0,i}=s_i$ for $1\le i\le A$. The remaining interior coefficients of the $p$ are determined uniquely coefficient by coefficient. At the block boundaries the equations give
$$
\begin{aligned}
 v'_{0,c-1}&=s_A,\qquad v'_{0,j-1}=-v_{m-1,j} &&(0\le j<c),\\
 v'_{d,j}&=-v_{d-1,j}+\sum_{k=0}^{m-1}K_{d,k} B_{j-k}
        &&(1\le d<m,\ 0\le j<c),\\
 K_{d,k}&= z_{m(m-d+1)-k}.
\end{aligned}                                                       \tag{3}
$$
The coefficient giving $v^\prime_{d,j}$ is the one of degree $m(m-d+1)$, from the top in block $d$ and the constant in block $d-1$. Coefficients outside the indicated middle range for $K$ are zero. This proves the section count and the surjectivity at zero. At $Z=1+y^r$ formula (3) gives surjectivity at infinity as well. Thus both surjections hold generically. The section dimension equals the Euler characteristic, so the section space and the first projection admit local bases and splittings near these examples.

## A sparse polynomial obstruction to a relation

Set $b=2m+2$. A relation on the $b$ blocks in (2) gives a path $v^0=0,\ v^b=0$ with $v^{h+1}=Pv^h+I s^h$ for $0\le h<b$. Use the generating polynomials of these sequences in the variable $w$, for times $0$ through $b-1$. Place hats over their symbols. The zero final state permits multiplication of the right side of (3) by $w$ without truncating. In particular $\widehat B_t=\widehat v_{0,t-1}$ for $0\le t<c$. Extend this list by
$$
                       \widehat B_{m-i}=w\widehat s_i
                             \qquad (1\le i\le A).
$$
We have $\widehat B_c=\widehat v_{0,c-1}$ and $\widehat B_{j+m}=w\widehat B_j$ for $1-m\le j<0$. Eliminating the internal indices $d$ in (3) now gives
$$
 \widehat B_j=(-w)^m\widehat B_{j+1}
       +\sum_{d=1}^{m-1}\sum_{k=0}^{m-1}
            (-1)^{m-d}w^{m-d+1} K_{d,k}\widehat B_{j-k}
                      \qquad (0\le j<c).                           \tag{4}
$$

Use $w=x^m$ and form
$$
\begin{aligned}
 C(x)&=x^{-m}\sum_{j=0}^{m-1}x^{m-1-j}\widehat B_j(x^m),\\
 S(x)&=1-(-1)^m x^{m^2+1}
           -\sum_{d,k}(-1)^{m-d}K_{d,k}x^{m(m-d+1)-k}.
\end{aligned}
$$
All $\widehat B_j$ for $0\le j<m$ have zero constant coefficient. Thus $C$ is a polynomial of degree at most $m(b-1)+A-1$, using the extra possible final coefficient only for $j\ge c$. In $x^m C$ the coefficients in each residue class are the $\widehat B_j$. Multiplication by $x$ reads $\widehat B_{j+1}$ in place of $\widehat B_j$ for $j<c$, and multiplication by $x^{-k}$ reads $\widehat B_{j-k}$ by the extension rule. Hence (4) says that **only** the residues $0,\ldots,A-1$ modulo $m$ can occur in $SC$. Its degree is at most $m(m+b-1)+A$, so it has at most $(m+b)A$ terms.

The free coefficients of $S$ range independently over degrees $m+1,\ldots,m^2-m$. We can choose $S$ to have a nonzero root of multiplicity at least $r-2m$. Indeed among the $r-2m+1$ exponents consisting of those degrees and $0,r$, impose vanishing of the first $r-2m$ Euler derivatives $(x\,d/dx)^j$ at one, starting at $j=0$. Every maximal minor is a nonzero Vandermonde determinant, so both end coefficients are nonzero. Rescale the polynomial and the variable to set the two end coefficients as prescribed. The same Vandermonde argument proves that any nonzero polynomial with at most $h$ terms has multiplicity at most $h-1$ at a nonzero root. Since
$$
                 (m+b)A=(3m+2)A\le r-2m ,
$$
we must have $SC=0$. The residue decomposition gives every $\widehat B_j=0$ and in particular every input $s^h=0$. This proves (2) on a nonempty open, which intersects the open of reduced general markings and the open of both endpoint surjections.

## Extracting the tests

We can impose at the same time that $[I,PI,\ldots,P^{a-1}I]$ spans $W$. At $Z=1+y^r$, (3) is a signed shift through every coordinate, starting at $(0,c-1)$ and ending at $(0,-1)$, and $I$ contains the starting direction. Thus this too is open and nonempty. It implies that $[P-\lambda,I]$ is onto for every scalar $\lambda$, since a left annihilator would be a left eigenvector killing every iterate. Consequently $\dim H_i=A$, by the equation $Pv+Is=(l/u_i)v$. Its endpoint at zero determines the whole section by injectivity of $I$.

On the normalization, $F_0$ splits as $\mathcal O(1)^A\oplus\mathcal O^{a-A}$. In fact the surjective evaluation at zero excludes negative summands and (2) excludes a nonzero section vanishing at both endpoints. Let $J$ be the subspace of values at zero of sections vanishing at infinity. It has dimension $A$, with $P J\subset\operatorname{im} I$. It is the fiber of the positive summands at zero, and their fiber at infinity is $\operatorname{im} I$. By (2) the subspace $J$ is in direct sum with the images of the blocks through $P^{2m}I$. To see this, apply $P$ to any proposed relation and use the independence through $P^{2m+1}I$.

For a normalized morphism $F_0\to\mathcal O$, its row at infinity is any $\varphi$ killing $I$ and then its row at zero is $\varphi P$. For $F_0\to\mathcal O(1)$ the two endpoint rows are arbitrary subject only to agreement on the corresponding positive summands, by the splitting. In particular both rows may vanish on the positive fibers independently. On descending a morphism to $F\to U$ the endpoint rows obey $l\alpha_\infty=C_\eta\alpha_0$. Thus for a given row $\gamma$ in component zero at zero we need the rows
$$
 l^{-k}\gamma P^{k-1}\quad (1\le k<m),\qquad
 \eta l^{-m}\gamma P^{m-1}\quad(k=0)
$$
at infinity. The first group imposes annihilation of the blocks through $P^{m-2}I$. The component-zero matching on the positive fibers imposes $A$ more independent conditions, since the restrictions of $\gamma$ to $J$ are independent from its restrictions on the blocks through $P^{m-1}I$. This proves the Hom dimension. It suffices for all these conditions that $\gamma$ vanish on $J$ and on the blocks through $P^{m-1}I$.

Choose a matrix $\Gamma$ of $A$ rows vanishing on $J$ and on the blocks through $P^{2m-1}I$ such that it restricts to an isomorphism on the value space of each $H_i$ at zero. To justify the choice, suppose a vector $v$ in this value space belongs to
$$
                   J+\sum_{k=0}^{2m-1}\operatorname{im} P^k I.
$$
Then $(P-l/u_i)v\in\operatorname{im} I$. By the proved independence with $J$, the component on $J$ is zero since $l/u_i\ne0$. Reading the remaining equation from the highest block down gives all components zero. Consequently each desired isomorphism is a nonempty open condition on $\Gamma$ and they hold simultaneously.

Now take as $\gamma$ the individual rows of $\Gamma P^d$ for $0\le d\le m$. These satisfy the sufficient vanishing conditions since $PJ\subset\operatorname{im} I$. For $v$ from $H_i$ we have
$$
                      \Gamma P^d v=(l/u_i)^d\Gamma v
$$
by the endpoint equation. Using $\Gamma v$ as the coordinates on $H_i$ proves the lemma.
