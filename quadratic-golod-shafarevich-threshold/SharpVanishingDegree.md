# First vanishing degree at the sharp quadratic threshold

Written proof companion to [the threshold note, §5](QuadraticThreshold-v5.pdf#page=5).
The proof and draft were developed with OpenAI models, as in the threshold note.

## Statements

Let $K$ be an infinite field, $n\ge1$, and $r=\lfloor n^2/4\rfloor+1$.
For a space $R\subset K^n\otimes K^n$ of dimension $r$, put
$A=T(K^n)/(R)$. Let $\nu_K(n)$ be the least possible index $j$ with
$A_j=0$. The first nonpositive coefficient index $D$ of
$1/(1-nt+rt^2)$ is a lower bound for this index.
Then $\nu_K(n)$ lies in $\{D,D+1\}$ for all $n$.
At $n=8,9,15$ the exact values are $12,16,27$, respectively.
These are minimum degrees for a single homogeneous relation space
used at every bond, not for independently chosen bond relations.

## Proof of the bound

1. [Lower bound and specialization](sharp-vanishing-degree/boundary.md).
   A rank witness over the algebraic closure of a field gives a nonempty
   open condition on the Grassmannian of relation spaces. Over an
   infinite field, affine charts give a point over the field itself.
2. [Even and large odd counts](sharp-vanishing-degree/one-step.md).
   The ordinary comparison settles several residue classes of $D$;
   for the other classes, strict slope paths and the requisite coupled
   comparison give vanishing after at most one more degree.
3. [Intermediate odd counts](sharp-vanishing-degree/short-odd-bound.md)
   and the [short unequal comparison](sharp-vanishing-degree/short-odd-comparison.md).
   The finite range is covered with an integer-coefficient recurrence
   and rational inequalities.
4. [Small cases and completion](sharp-vanishing-degree/last-odd.md).
   Use the [weighted integer test](sharp-vanishing-degree/weighted-certificate.md)
   for $n=2,3,5$, and the [integral comparison](sharp-vanishing-degree/seven-uniform.md)
   for $n=7$. At $n=1$ the relation $x_1^2=0$ attains $D=2$.
   The ordinary comparison gives bounds at $9,11,13$; the remaining
   odd cases $15,17$ are addressed by the explicit comparison in the
   completion proof. These cases and the even range exhaust $n$.

## Proofs at $D$ for $8,9,15$

- For eight generators, use the [early comparison](sharp-vanishing-degree/early-eight.md)
  followed by the central comparison certified in the
  [integral small cases](sharp-vanishing-degree/integral-small.md).
  Both comparisons are open conditions on the same parameters;
  their rank-witness specializations need not coincide.
- For nine generators, the [integral small cases](sharp-vanishing-degree/integral-small.md)
  give degree 16, with the two outer blocks reversed in order as required
  and one strict middle path using the same relations.
- For fifteen generators, the [integral comparison at degree 27](sharp-vanishing-degree/integral-fifteen.md)
  uses the corrected input $139/17$ and first-order variations of the marks.
  The three independent column selections give determinant gcd one.

These accompanying proofs include the reductions from bundle comparisons to
word-space rank and the checks that reductions and specializations preserve
the relevant open conditions. The finite checks verify particular arithmetic
or integral ranks; they are not a substitute for those reductions.
No Lean or Palomar verification is asserted for this extension. In particular,
the result does not assert $D$ in every rank or the full generic Hilbert series.

## Reproduce the finite checks

From the directory containing this companion, enter `sharp-vanishing-degree`.
The slope and sector scripts use Python 3's standard library. The determinant
scripts use NumPy and python-flint (0.9.0); leave Python assertions enabled.
Use a C++17 compiler for the integer weight test.

```sh
cd sharp-vanishing-degree
python3 -B sector-width.py
python3 -B one_step_bound.py
python3 -B short_odd_bound.py
python3 -B general-slopes.py 9 13
python3 -B lattice_paths.py 9
python3 -B seven_uniform.py
python3 -B last_odd.py
OPENBLAS_NUM_THREADS=1 python3 -B early_eight.py
OPENBLAS_NUM_THREADS=1 python3 -B integral_small.py 9 8
OPENBLAS_NUM_THREADS=1 python3 -B integral_fifteen.py
g++ -std=c++17 -O3 weighted-certificate.cpp -o /tmp/quadratic-weight-check
/tmp/quadratic-weight-check
```

The source manifest is separate from the main project's Lean and Palomar files.
