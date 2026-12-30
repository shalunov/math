# Minkowski’s Product Conjecture in Dimensions up to 50

[![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000295.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000295&version=1)

**Eight new dimensions of a century-old problem: 43 through 50.**
This extends the range of the dimension-42 [September 2026
working draft of Ordentlich, Weiss and Klartag][owk]. [Remak’s 1923
paper][remak] states the general problem and treats three dimensions.
The result below covers every dimension from 1 to 50. It does not address
higher dimensions.

Imagine a grid in the plane. Stretch it, tilt it, and slide it around, keeping
the area of each cell equal to one. Some grid point must have coordinates
whose absolute product is at most $1/4$. The point need not be close to the
origin in the usual sense: a small first coordinate can compensate for a
large second one. The product conjecture asks for the corresponding guarantee
in every dimension.

## The product bound for every lattice shift

In dimension $n$, take all integer combinations of $n$ independent vectors.
They form a **lattice**. Suppose the parallelepiped they span has volume
one. Translate the lattice by any vector. There is a point of the translated
lattice whose absolute coordinates multiply to at most $2^{-n}$.

More generally, write the generating vectors as the columns of a real
matrix $A$. The cell volume is $|\det A|$. For every nonsingular $A$ and
every target $c$, **one integer vector** $x$ satisfies

$$
\prod_{i=1}^n |(Ax)_i-c_i|\ \leq\ \frac{|\det A|}{2^n}.
$$

Theorem 1.1 of the [working draft][owk] bounds the **infimum** for
$n\leq 42$. An infimum can be approached without being attained. Here an
actual point meets the threshold, even when the infimum equals that
threshold. The assertion is not that every infimum is attained.

## All equality cases for Minkowski’s product bound

Start with the ordinary integer lattice and put the target halfway between
successive integers in every coordinate. Each error is at least $1/2$,
so the product cannot be smaller than $2^{-n}$.

Up to separate stretches along the coordinate axes, **this is the only
obstruction to a strict improvement**. The lattice must be a rectangular
grid parallel to the coordinate axes, and the target must be the center of
one of its cells. Equivalently, one can multiply each row of $A$ and the
corresponding coordinate of $c$ by the same positive factor so that the
matrix has integer entries and determinant $\pm1$ and every target
coordinate is an integer plus $1/2$. Changing the integer basis leaves the
grid unchanged. The test concerns the best possible product, not whether
some nonoptimal point happens to give equality.

## The sharp mean-square distance bound for stable lattices

Choose a point uniformly in a lattice cell and measure its squared Euclidean
distance to the nearest lattice point. Call the average $M$. For the integer
lattice, one coordinate contributes $\int_{-1/2}^{1/2} t^2\,dt=1/12$, so
$M=n/12$.

A unit-volume lattice is **stable** if every nonzero sublattice has cell
volume at least one in its own span. This prevents an exceptionally dense
lower-dimensional part. For every such lattice,

$$
M\ \leq\ \frac{n}{12},
$$

with equality **if and only if** the lattice is the integer lattice up to
an orthogonal transformation. Unlike the coordinate product, Euclidean
distance is unchanged by an arbitrary rotation. This explains the different
equality cases.

In the formal statement, $U$ lists integer combinations of the basis
vectors. The determinant of $(AU)^{\mathsf T}(AU)$ is the square of the
volume they span. Only independent families of ranks $1$ through $n-1$
need testing: in full rank the volume is the absolute determinant of a
nonsingular integer matrix. The distance integral is over $x\in(0,1]^n$
with the point $Ax$ in the cell. Its integrand is the infimum over the
integer choices of $z$ of $\|A(x-z)\|^2$.

## Why the argument reaches 50

A tempting approach is to bound the **largest** distance to a lattice point
by $\sqrt n/2$ for every unit-volume lattice whose shortest vectors span
space. Those lattices are called well-rounded. [Regev, Shapira and Weiss][woods]
disproved this conjecture of Woods in every dimension from 30 on. Their
counterexamples do not disprove the product conjecture.

The proof instead controls an **average** for **stable** lattices. Here is
how the parts fit together. The file names below are relative to
[Minkowski50](Minkowski50/).

1. **Reduce to stability.** Positive rescaling along each axis changes the
   coordinate product and the cell volume by the same factor. A covering
   argument in logarithmic scale coordinates, using the lattice filtration
   and Brouwer’s fixed-point theorem, produces a stable representative
   (FlagFixed, FlagOrbit). This proves the needed orbit statement rather
   than assuming it. See [Shapira–Weiss][sw] for the closure approach
   and [Solan][solan] for actual intersection.
2. **Keep the cost of changing layers.** Following [the draft][owk],
   slice the lattice into parallel layers. A nearest point can lie outside
   the closest layer. The extra vertical error then forces an improvement
   in the horizontal error. At a constrained maximum of the average,
   a first-variation argument selects a useful layer direction
   (Strips, Variation, FastFinish). A lower-dimensional recurrence tracks
   the deficit $n-12M$ as a function of the shortest length in the dual
   lattice. Compactness supplies the maximum and the boundary case splits
   into lower-dimensional factors (Attain, Boundary, HFinal).
3. **Add a second estimate where the recurrence loses strength.** Dual
   vectors are the frequencies of periodic functions on the lattice.
   When all nonzero frequencies are long, average the squared distance
   against a compactly supported radial kernel. Bound the nonconstant
   Fourier terms by Cauchy–Schwarz, a gradient estimate and a weighted sum
   over the dual lattice (WaveCS, SpecFinish). A differential inequality
   for the radial transform and a spherical packing estimate control the
   sum including its infinite tail (WaveODE, Sonin, Slab, TailFinal).
4. **Check the finite inequalities exactly.** The dimension tables in
   Profiles, Check02 through Check50 and Plans encode bounds, not
   assumptions. Recurrence, Register and Step50 link them to the geometric
   inequalities. Lean verifies the certificates by kernel reduction.
   There is no sampling of lattices and no trusted floating-point output.
5. **Return to the product.** The squared covering radius is at most
   $3M$, so the mean-square bound gives a point at squared distance at most
   $n/4$. The arithmetic–geometric mean inequality applied to the squared
   coordinate errors gives the claimed product. Orbit and Cubic also
   handle the limiting equality case for the existence proof. Sharp
   characterizes equality: at a cubic deep hole the corner errors must
   all have equal absolute coordinates for the product to be extremal.
   This forces axis alignment.

The comparison is with Theorems 1.1 and 1.2 of the specified draft, which
the authors describe as not yet checked by them. The proof adapts their
ideas but does not assume the draft’s theorems or computations.
This is a range extension, not a priority claim about every component or a
solution of the [unrestricted catalogue problem][catalogue].

Subsequent related work: [Klartag–Ordentlich–Weiss (12 December 2026)][kow-dec]
claim the product inequality and equality case in all dimensions; the authors say
that they have not yet verified the proof. [Laarhoven (15 December 2026)][laarhoven-dec]
claims the all-dimensional stable-lattice covering-radius bound and the sharp
mean-square bound through dimension 57; he also states that independent
verification is incomplete. These written claims are distinct from the
machine-checked results presented here.

## Reading and checking the formalization

[Challenge.lean](Challenge.lean) states the three results directly in
Mathlib terms, in the order above. [Solution.lean](Solution.lean) connects
them to the proof, including the conversion from a torus average to the
unit-box integral. The three public names are
**MinkowskiProduct.product50**, **MinkowskiProduct.equality50** and
**MinkowskiProduct.stable_sharp50**.

Use the [repository build instructions](../README.md#reproduce) in this
directory. The earlier development was checked and replayed by the
Lean 4.33.1 kernel with only propext, Classical.choice and Quot.sound.
That check is distinct from the registry build at the
[project pin](lean-toolchain).

Stanislav Shalunov directed the research and is the responsible maintainer.
AI agents developed the arguments, search, certificates and Lean proofs;
no independent human review is claimed. See [formalization.yaml](formalization.yaml)
for sources and methods, [NOTICE](NOTICE) for upstream contributions and
[CITATION.bib](CITATION.bib) to cite this work. The repository is
[Apache-2.0](../LICENSE); the included Brouwer sources retain their
[MIT license](FixedPointTheorems/LICENSE).

[owk]: https://www.weizmann.ac.il/math/klartag/sites/math.klartag/files/uploads/Minkowski_42_revised_0.pdf
[kow-dec]: https://www.math.tau.ac.il/~barakw/papers/minkowski_dec14.pdf
[laarhoven-dec]: https://hexagonmath.org/pdf/2612.01886v3
[remak]: https://gdz.sub.uni-goettingen.de/download/pdf/PPN266833020_0017/LOG_0006.pdf
[woods]: https://arxiv.org/abs/1604.07644
[sw]: https://doi.org/10.4171/JEMS/628
[solan]: https://arxiv.org/abs/1612.08765
[catalogue]: https://lefttosolve.com/p/minkowski-product-linear-forms
