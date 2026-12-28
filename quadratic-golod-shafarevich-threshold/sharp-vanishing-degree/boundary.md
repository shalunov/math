# First vanishing at the quadratic threshold

Write $A=T_K(V)/(R)$, with $\dim V=n\ge1$ and $\dim R=r=\lfloor n^2/4\rfloor+1$ in $V^{\otimes 2}$. Set $\nu(A)=\min\{j\ge 1:A_j=0\}$, allowing infinity, and $\nu_K(n)=\min_R\nu(A)$. We use the degree of the first zero, which exceeds the top degree of a finite-dimensional algebra by one.

## What the lower bound gives

Put $\delta=4r-n^2$, so $\delta=4$ for even $n$ and $\delta=3$ for odd $n$. Define

$$
\theta=\arctan(\sqrt\delta/n),\qquad
D(n)=\left\lceil\frac{\pi}{\theta}\right\rceil-1.
$$

Then $\nu_K(n)\ge D(n)$ in every characteristic. Equality is the specific attainment problem under investigation.

To prove this put $h_j=\dim A_j$. With the last letter split off, the sequence

$$
 A_{j-2}\otimes R\longrightarrow A_{j-1}\otimes V
 \longrightarrow A_j\longrightarrow 0
$$

is exact for $j\ge 2$. Indeed a word multiple of a relation with a nonempty right multiplier already dies on splitting off the last letter. The other multiples constitute the first map. Write $e_j$ for the kernel dimension of that map. For $C(t)=1/(1-nt+rt^2)=\sum c_jt^j$ we have

$$
 h_j=c_j+\sum_{i=2}^j e_i c_{j-i},\quad
 c_0=1,\quad c_1=n,\quad c_j=nc_{j-1}-rc_{j-2}.
$$

The roots of $z^2-nz+r$ are $\sqrt r e^{\pm i\theta}$. Subtraction of their powers gives

$$
 c_j = r^{j/2}\frac{\sin((j+1)\theta)}{\sin\theta}.
$$

These are ordinary integer dimensions and inequalities on integers, regardless of the characteristic. The first $j$ with $c_j\le0$ is exactly $D(n)$, since at the first crossing $(j+1)\theta\in[\pi,\pi+\theta)$. Thus $h_j\ge c_j>0$ for $j<D(n)$. All subsequent degrees vanish once one does. Equivalently, $D(n)$ is the first $k\ge2$ such that $r\ge n^2/(4\cos^2(\pi/(k+1)))$.

For $n=1,2,3$ one gets $D=2,3,5$ and $c_D=0$. For $n\ge4$, $2\cos(2\theta)=n^2/r-2$ is rational and strictly between 1 and 2. If $\theta/\pi$ were rational this number would be an algebraic integer, hence integral. So $c_D<0$ for $n\ge4$. Vanishing at $D$ imposes the exact budget
$$
 \sum_{i=2}^{D} e_i c_{D-i}=-c_D.
$$
For negative $c_D$ the budget alone does not force the earlier $e_i$ to be zero. The target is weaker than prescribing the entire generic series.

The even and odd asymptotic slopes of $D(n)$ are $\pi/2$ and $\pi/\sqrt3$, respectively, with additive error $O(1)$. The recurrence computes $D$ exactly without floating-point rounding.

| $n$ | $r$ | $D$ | $c_{D-1}$ | $c_D$ |
|---:|---:|---:|---:|---:|
|1|1|2|1|0|
|2|2|3|2|0|
|3|3|5|9|0|
|4|5|6|44|−29|
|5|7|9|1026|−3725|
|6|10|9|7696|−7584|
|7|13|12|1275120|−235871|
|8|17|12|4839120|−4291039|
|9|21|16|4342010751|−18096425541|
|10|26|15|7358602624|−3494830080|

## Attainment over infinite fields

For each $k$ form the universal matrix $M_k$ over the polynomial ring over $\mathbb Z$ in the $rn^2$ coefficients of an ordered tuple $(f_1,\ldots,f_r)$. Its columns are the coordinates of $u f_a v$ for all words $u,v$ with $|u|+|v|=k-2$. It has $n^k$ rows and $(k-1)rn^{k-2}$ columns. The following are equivalent for any infinite field $K$ and $k=D$.

1. Some $r$-plane over $K$ has first vanishing degree $D$.
2. A nonempty Zariski open dense set of $r$-planes over $K$ has first vanishing degree $D$.
3. Some maximal minor of row size $n^D$ of $M_D$ is a nonzero polynomial over the prime field of $K$.
4. An example exists over any one extension field of $K$, allowing $K$ itself.

Indeed full row rank means $A_D=0$, and the lower bound rules out earlier vanishing. Dependent relation tuples cannot give full rank since $r-1\le n^2/4$ makes all the inverse-series coefficients positive (real positive characteristic roots, with the repeated-root formula at equality). Full rank is open, invariant under basis changes of the relations, and descends on the ordinary affine charts of the Grassmannian. This Grassmannian is irreducible as the image of the full-rank frame space. Polynomial nonvanishing over the infinite field follows by induction on the number of variables. These observations prove all four equivalences. The same reasoning for any $k$ applies to vanishing *by* $k$.

Let $g_n$ be the nonnegative gcd of all integer coefficients of all these minors, using 0 for an all-zero family. The precise characteristic criterion for infinite fields is $g_n\ne0$ in characteristic zero and $p\nmid g_n$ in characteristic $p$. In particular one witness modulo a prime proves characteristic zero and all but finitely many positive characteristics. A failed specialization does not prove an obstruction. Establishing $g_n=1$ would settle every infinite field. The criterion by itself does not compute $g_n$.

