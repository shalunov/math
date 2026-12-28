# Degree 27 on fifteen generators over every infinite field

**Theorem.** The minimum first vanishing degree with fifteen generators and 57 independent quadratic relations is **27 over every infinite field**. The minimum is generic in each case.

Use the [outer argument](outer-blocks.md) with $p=8,q=7,j=9,h=11,k=5$. In contrast to the numerical choice in [outer-cases.md](outer-cases.md), take
$$
                  x=139/17,\qquad y=36/5,\qquad \sigma=39/5 .
$$
The [verifier](integral_fifteen.py) calls the exact path calculation of [lattice_paths.py](lattice_paths.py). In particular the maximum at length eight is $49/6<139/17$. The checked middle path runs from $780001/100000$ through $145741/20000$. All the slope conditions are valid in every characteristic by [general-characteristics.md](general-characteristics.md) and [chain-monodromy.md](chain-monodromy.md). We need the small derivative at these new inputs. Its dimensions are
$$
        A=4,\quad B=111,\quad A'=3,\quad B'=12,\qquad
                  rAA'=684,\qquad BB'=1332 .
$$

## Moving the marks

Use the [integral cyclic resolution](integral-cyclic.md) and the formulas of [integral-small.md](integral-small.md), with local types
$$
              (8,7,139,17,1),\qquad (7,8,36,5,-1).
$$
Thus initially
$$
       X^{57}=1,\quad Y=X^8,\qquad u^{57}=1,\quad v=(-u)^7.
$$
Use line gluing 1 and the floor-increment cyclic inputs of parameter 1. As in [early-eight.md](early-eight.md) insert a physical scale $\rho$ on the second chart, keeping the right input in this scaled chart with unchanged parameters. At the initial marks the right residue system has **nine excess dimensions**. It is independent of $\rho$ in these frames, since the right output and upper comparison bundle are on the first chart. All other systems are surjective at $\rho=1$ and remain so for generic scale.

In the fixed algebra $k[z]/(z^{57}-1)$ vary the marks by
$$
                  X=z(1+e z^3),\qquad Y=z^8\pmod {e^2}.
$$
Higher terms may vary freely starting in order two. The power charts are valid, including in characteristics 3 and 19. The norm of $X$ has first derivative zero since multiplication by $z^3$ has zero trace. Thus by (2) of [integral-cyclic.md](integral-cyclic.md) the upper gluing on the right has no first variation.

Here is the precise derivative used on the right. Use the residue convention of (3)–(5) of [early-eight.md](early-eight.md) with fixed functional $[1]_z$. Write $R_j$ for the $j$th row of the residue variables, $0\le j<8$, $C(Y)$ for the input section matrix, and $d_j=57-8+[j=0]$. The equations are
$$
\begin{aligned}
 [1]_z R_j C(Y) X^i &=0 &&(1\le i<57-d_j),\\
 [1]_z\left(R_j C(Y) X^{57-d_j}+ R_{j-1} C(Y)\right)&=0
                          &&(j-1\bmod 8).
\end{aligned}
$$
Indeed these are the dual conditions against all sections of the line tensored with the dual upper bundle. The inverse transpose of the cyclic gluing of parameter 1 is the same cyclic permutation. Free powers give the first equations, and tops determined by preceding constants give the second. At the cyclic marks these are exactly the numerator equations of [integral-small.md](integral-small.md), with the free powers ordered decreasingly. For the derivative replace each $X^i$ by $i z^{i+3}$, leaving the other data fixed. In particular the term with no power has zero variation.

## Rank and lifting

The right residue matrix has sizes $2268$ by $2280$. Sparse unit elimination gives integral bases for its kernel and the kernel of its transpose of dimensions 21 and 9. On those bases the derivative induces a $9$ by $21$ matrix. The verifier checks an integral left inverse of its transpose by Hermite reduction. Thus it is onto in every characteristic. The selected twelve columns are integral solutions of the induced homogeneous equations, and the code checks them and the original equations. Their independence can also be read from the final minor.

After eliminating an initial unit minor, the remaining equations are divisible by $e$ with leading matrix the induced derivative. Dividing by $e$ and using its surjectivity shows that all the selected columns lift to formal solutions and the general dimension is twelve. The other three systems admit full row minors of determinant $\pm1$ already at the cyclic point, proved by the same sparse elimination as for nine generators. The section systems have expanded nullities 228 and 171, and the left residue system nullity 111. The split section surjections give the required ranks over the label algebra and permit lifting. These arguments give the expected Hom dimensions at general marks.

## Integral derivative

With $\rho$ still generic, take the mark limit $e\to0$ on the lifted tests. Then use the uniform collision $\rho\to1$ of [integral-graphs.md](integral-graphs.md). The composition scalars and varied entries are exactly $N_L,N_R,M_L,M_R$ of [integral-small.md](integral-small.md) with the types displayed above. Use the single integer matrix $T$ in [integral_fifteen.py](integral_fifteen.py). Take every 57th section vector on either side starting with the first. Multiply each of the four selected left vectors by every power $1,u,\ldots,u^{56}$, giving cyclic shifts of the entries since $u^{57}=1$. On pairing with the three selected right vectors one gets 684 tests against the 1332 residue pairs by
$$
                       [1]_u(M_L N_R+N_L M_R).
$$
These are legitimate combinations of the lifted tests even before their independence is established. The exact integer bounds in the common routines of [integral_small.py](integral_small.py) are checked with $r=57$.

The transcript records the full integer determinants with independent column selectors modulo 2, 3 and 5 in order. Their successive common divisors after the second and third tests are **5 and 1**. Run with NumPy and python-flint and assertions enabled.

~~~
OPENBLAS_NUM_THREADS=1 python3 integral_fifteen.py
~~~

This proves the derivative in every characteristic. Lifting, smoothing and passage to general data are as in [integral-small.md](integral-small.md), using coprimality of both input types. The two outer changes give the middle path on one common choice of relation space. Thus degree 27 vanishes, and [boundary.md](boundary.md) supplies the lower bound and the remaining statements. This does not require rational geometric data over any specified finite field.
