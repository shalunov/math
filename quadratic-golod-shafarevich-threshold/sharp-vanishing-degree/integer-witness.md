# A single specified relation space in characteristic zero

Whenever the vanishing test in [elliptic.md](elliptic.md) succeeds at degree $k$, it proves a nonempty open condition. Here is an optional way to get an entirely specified integral tuple from that result. The cost is very large coefficients. The same prescription works after *any* proof of a nonzero full-size minor over characteristic zero, including a successful exact rank proof modulo a prime.

Order the generators $x_0,\ldots,x_{n-1}$. Set
$$
 N=n^k,\qquad B=2+(N!),\qquad M=1+(k-1)n^{k-2}.
$$
For $0\le a<r$ impose the relations
$$
       f_a=\sum_{0\le i,j<n} B^{\,M^{a n^2+i n+j}}\ x_i x_j . \tag{1}
$$
Then $A_k=0$. In particular this gives a fixed formula over $\mathbb Q$ for each sharp case in [degree-estimate.md](degree-estimate.md), with $k=D(n)$.

Indeed some $N$-rowed minor of the universal degree-$k$ multiplication matrix is a nonzero polynomial over $\mathbb Z$ by hypothesis. Each individual degree is at most $M-1$ because each coefficient occurs in at most that many columns. The products in the determinant expansion are signed monomials or zero, so the sum of absolute values of the combined coefficients is at most $N!$. The substitution (1) assigns distinct exponents of $B$ to distinct monomials by uniqueness of base-$M$ expansions. The highest remaining power dominates the sum of all smaller terms, giving a nonzero integer determinant. This proves the rank claim without needing to identify which full-size minor was nonzero. The $r$ relations are independent by the lower bound for $r-1$.

This prescription is for exact specification, not efficient computation. Reduction of the particular integers in (1) modulo a prime need not preserve their rank. For a field of positive characteristic with a nonzero universal minor, the same substitution with $B$ an indeterminate gives an explicit tuple over a rational function field, because distinct monomials still have distinct exponents. For an actual finite field the separate test and size bound in [boundary.md](boundary.md) apply.
