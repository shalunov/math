# A full-rank certificate by integer weights, valid in every characteristic

The small cases through six letters were previously claimed in the literature discussed in [boundary.md](boundary.md). The binary computations cited there alone need not survive reduction at odd primes. We give a separate **all-characteristic** method and explicit certificates for $n=2,3,4,5$. Together with the elliptic result at $n=6$ and the immediate $n=1$ case, these prove the sharp first zero over **every infinite field** for $n\le6$. We make no claim about the other coefficients of the generic series or about priority for the small degrees.

## Integer test

Fix $n,r,d$ with $1\le r<n^2$. Number the letters from zero and set $j=an+b$ for the pair $x_ax_b$, abbreviated $X_j$. Choose nonnegative integer weights $u_j$, used unchanged at every position. A context consists of a position of two adjacent letters and a choice of all the other letters of a length-$d$ word. Write $w(c,j)$ for filling context $c$ with pair $j$.

Start with integers $v_w=0$ indexed by the words. A step selects a position and performs the following operations for each context at that position. The contexts are disjoint within the step.

1. Take $h$ to be the $(r+1)$-st smallest of the $n^2$ numbers $u_j+v_{w(c,j)}$, counting multiplicity.
2. For all pairs at once set
$$
              v_{w(c,j)}\leftarrow\max(v_{w(c,j)},h-u_j).
$$

**Certificate.** Suppose after $s$ steps every $v_w$ is positive. Then the following $r$ explicit relations give $A_d=0$ over $k(T)$ for every field $k$:
$$
  f_i=\sum_{j=0}^{n^2-1} T^{N u_j+ij}X_j,\qquad
 0\le i<r,\qquad N=(s+1)\big(1+(r-1)(n^2-1)\big).              \tag{1}
$$
Over characteristic zero one can set $T=2$ in (1). Over each infinite field a general scalar $T$ works. The open-rank argument gives the generic result over that field.

### Proof by a strict inequality at every word

For each word $w$ let $s_w\in\{1,\ldots,s\}$ be its last strict update, $c_w$ its context then, and
$$
                          z_w=v_w-\frac{s_w}{s+1}
$$
using the final integer values. At that step for that context, let $J_w$ be the set of pairs with score strictly below the old threshold $h$ before the update. This set has at most $r$ members. It contains the pair $j_w$ in $w$, and $u_{j_w}+v_w=h$. Every pair outside $J_w$ had score at least $h$ then. If its score is still exactly $h$ in the end, it has not been raised at or since that step, so its last update is strictly earlier. If larger, the increase above $h$ is at least one. In either case for $j\notin J_w$ we have
$$
       u_j+z_{w(c_w,j)}\ \ge\ u_{j_w}+z_w+1/(s+1).              \tag{2}
$$

Build one row per word in the span of all contextual multiples of (1). In context $c_w$ combine the $r$ rows using as coefficients the coefficients in increasing powers of $X$ of
$$
                P_w(X)=\prod_{i\in J_w\setminus\{j_w\}}(X-T^i).
$$
The degree is at most $r-1$. The entry at pair $j$ is $T^{Nu_j}P_w(T^j)$. All other members of $J_w$ disappear. Every nonzero polynomial $P_w(T^j)$ has lowest coefficient $1$ or $-1$ and lowest exponent between zero and $(r-1)(n^2-1)$. This follows by multiplication of the binomials with distinct exponents, and persists in every characteristic.

Scale each word column by $T^{N z_w}$, an integral power. By (2) the entry at $w$ is the **unique** nonzero entry of smallest order in its row, and its lowest coefficient is a unit over $\mathbb Z$. Thus the determinant of the scaled square matrix has lowest coefficient $1$ or $-1$. In particular it is nonzero over every $k(T)$. This proves full rank. At $T=2$ the corresponding integer determinant is a power of two times an odd number, also nonzero. The independence of (1) over the function field follows already from Vandermonde, and the same applies to the characteristic-zero specialization. Over an infinite field avoid the roots of the nonzero determinant and the finitely many exceptional Vandermonde values. This proves the assertions.

The test has a second description. Over a Laurent series field use distinct constant tags $\alpha_j$ in place of $T^j$ in the Vandermonde matrix, keeping the factor $T^{u_j}$. In a nonzero dual tensor normalize the least coefficient valuation to zero. In every nonzero slice the least valuation after adding the weights has to occur at least $r+1$ times, since any at most $r$ of the Vandermonde columns are independent. The update therefore preserves lower bounds on all coefficient valuations, a contradiction when all bounds are positive. This second argument requires sufficiently many distinct constants. The strict-inequality proof gives the single-parameter formula (1) without this requirement.

## Reproducible weights

The [verifier](weighted-certificate.cpp) uses base-$n$ word indices, with the last letter least significant. Each sweep processes positions from the rightmost bond to the leftmost. Multiply the number of sweeps by $d-1$ for the step count $s$ in (1). In row-major pair order the weights are

~~~text
n=2    1 0 2 1
n=3    14 176 169 7 189 176 56 0 115
n=4    14 176 169 7 189 176 56 0 115 10 165 18 22 88 133 67
n=5    201 454 342 680 211 109 132 512 752 178 647 447 863 29 114
       540 882 206 149 50 240 94 311 227 213
~~~

| $n$ | $r$ | $d=D$ | sweeps | minimum final value | maximum final value |
|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 3 | 4 | 5 | 8 |
| 3 | 3 | 5 | 30 | 273 | 758 |
| 4 | 5 | 6 | 64 | 34 | 561 |
| 5 | 7 | 9 | 570 | 2 | 2610 |

Run the following commands to reproduce the transcript.

~~~sh
g++ -std=c++17 -O3 weighted-certificate.cpp -o weighted-certificate
./weighted-certificate
~~~

This calculation uses only integer order statistics and comparisons, with no assumptions on ranks of random matrices. For example the last run checks $5^9=1953125$ words. At 512 sweeps four entries are still zero, and at 570 all are positive. Within one position the maximum can rise by at most the weight range. The source checks a bound on all cost arithmetic. The largest word count used is below $2^{21}$. At the largest stride the final multiplication by $n$ still gives a stride below the word count. The conclusion is sharp by the lower bound in [boundary.md](boundary.md).

## Scope

A failed weight list proves no obstruction for ordinary quadratic relations. The parameter $T$ need not have a suitable value in a prescribed small finite field. In particular specializing the integer example $T=2$ in characteristic two is not the argument. The theorem in that characteristic comes from the lowest coefficient and the open-rank criterion.
