# Mathematical research and Lean formalizations

[![Pinned Lean: 4.35.0](https://img.shields.io/badge/Lean-4.35.0-555.svg)](lean-toolchain)
[![Palomar registry entries](https://data.palomar-registry.org/badges/repo/shalunov/math.svg)](https://palomar-registry.org/?repo=shalunov%2Fmath)

Mathematical research, including standalone papers and a monograph. Verification status is given for each project. Projects packaged for Palomar have a statement (`Challenge.lean`), a proof (`Solution.lean`), and source, credit, and AI-use notes (`formalization.yaml` and `NOTICE`).

## Monograph

### [Invariants and Universality](invariants-and-universality/)

A research monograph developing an exact restriction theory for countable Friedman–Stanley jumps. It determines when every Borel equivalence-preserving map from a jump must leave a copy of a prescribed smaller jump inside the inverse image of one target class. An ordinal formula gives the greatest degree forced in such a fiber; for systems of rules governing countably many observations, all conditional bounds are attained simultaneously whenever the rules with no greatest permitted ordinal length constrain only countably many distinct sets of answers. There is no restriction on the number of sets of answers being conditioned on. Applications range from the geometry of measure extensions and optimal transport to universality of graphs and algebras, and results toward Martin's and Weiss's conjectures.

**89 distinct open problems answered in full; 25 partial or restricted answers.** Among the answers are Shani's regular-jump question, Kechris–Wolman's invariant-choice conjecture, Jaffe's coupling-duality conjecture, Grebík–Higgins's bounded-degree complexity question, Sacks's degree-invariant Post problem, and Rotbart's linear-size finite induced-universal planar-host question. The count and scope are documented in the [problem and credit ledger](invariants-and-universality/Count-and-scope.md).

[Read the monograph (PDF)](invariants-and-universality/Invariants-and-Universality.pdf) · [Full index of open problems and solutions (PDF)](invariants-and-universality/Invariants-and-Universality.pdf#nameddest=chapter*.3) · [TeX sources](invariants-and-universality/Source/) · [Lean proof index](invariants-and-universality/lean/Recent-coverage.md). [![Lean 439/518 indexed](https://img.shields.io/badge/Lean-439%2F518%20indexed%20results-green.svg)](invariants-and-universality/lean/)

## Standalone results

### Exponential-algebraic closedness over additive surfaces

Can a system of polynomial equations in complex arguments and their exponentials have a solution when the arguments move on a surface, even if there are many exponential coordinates? Yes: under freeness and rotundity, Theorem 1 gives existence whenever the additive projection has dimension at most two, in any positive ambient dimension. Theorem 2 is separate: for closed irreducible free strictly rotund fourfolds in four additive and four multiplicative coordinates, if the additive image closure has dimension three, the smooth transverse exponential pairs are Zariski dense. Both results are unconditional. Under the local rank-three numerical hypothesis L3, Theorem 2A drops strict rotundity in the fourfold setting and proves existence only. Theorem K.1 strengthens the strictly rotund cylindrical case: under numerical complex Schanuel, for each field of definition of finite transcendence degree, the smooth transverse exponential points generic over that field are Zariski dense.

**[Rank-five companion](exponential-algebraic-closedness-surfaces/strong-eac-rank-five/):** Assuming numerical complex Schanuel, every irreducible free rotund variety of ambient rank at most five has an exponential point generic over any prescribed finitely generated field of definition. The companion includes the supporting proofs and is not Lean-formalized.

[Paper and Lean project](exponential-algebraic-closedness-surfaces/) · [Lean existence](exponential-algebraic-closedness-surfaces/lean/EACSurfaceExistence16.lean) · [Lean curve density](exponential-algebraic-closedness-surfaces/lean/EACCurveDensity.lean#L10) · [Lean strict-surface density](exponential-algebraic-closedness-surfaces/lean/EACStrictSurfaceDensity.lean#L89).

**Verification:** Lean 4.35.0 verifies Theorem 1(i) ([original replay](exponential-algebraic-closedness-surfaces/lean/verification/replay43/receipt.json)) and separately checks the two branches of Theorem 1(ii): [curves](exponential-algebraic-closedness-surfaces/lean/verification/curve-density/receipt.json) and [strictly rotund surfaces](exponential-algebraic-closedness-surfaces/lean/verification/strict-surface-density/receipt.json). A [separate Lean partial for Theorem 2A](exponential-algebraic-closedness-surfaces/lean/preserved-codex/theorem-2a-endpoint-torsion/README.md) covers an endpoint reduction and torsion tests, not the whole theorem or its L3 hypothesis. Theorem 2, the quantitative refinement, Theorem K.1, and the rank-five companion are not Lean-verified here. [![Lean kernel replay passed](https://img.shields.io/badge/Lean%20kernel-replayed-555.svg)](exponential-algebraic-closedness-surfaces/lean/verification/replay43/receipt.json)

### No finite reversible currency for tripartite entanglement

Two laboratories can reversibly convert any shared pure entangled state into Bell pairs in the many-copy limit. Bennett, Popescu, Rohrlich, Smolin and Thapliyal asked in 1999 whether a finite list could play the same role for three laboratories. [No finite list works](tripartite-entanglement/): for any candidate list, there are states for which at least one conversion direction has exponentially small fidelity, even allowing separable channels and a limited supply of auxiliary entanglement.

The [signed-rate theorem](signed-tripartite-entanglement/) goes further: no finite catalogue works even if the parties may borrow entanglement and repay it at the agreed rates. There is an explicit infinite family of states such that a list of $k$ extra resources can reversibly generate at most $k$ of them, even with Bell pairs and GHZ states available. Lean verifies the all-block-length obstruction, including mixed resource catalogues; the [paper](signed-tripartite-entanglement/signed-entanglement.pdf) also treats subsequences and auxiliary assistance beyond that formalized scope.

[Bennett et al. (1999), signed exchange](https://arxiv.org/pdf/quant-ph/9908073v1#page=11) · [Acín, Vidal and Cirac](https://arxiv.org/abs/quant-ph/0202056).

**Signed verification:** all-block-length obstruction. [![Palomar preflight passed](https://img.shields.io/badge/Palomar%20preflight-passed-2563eb)](https://github.com/shalunov/math/actions/runs/49328439570/job/151790910415)

[Bennett et al. (1999)](https://arxiv.org/pdf/quant-ph/9908073v1#page=9).

**Original verification:** Lean 4.35.0 and independent kernel replay; includes mixed assistance. [![Palomar preflight passed](https://img.shields.io/badge/Palomar%20preflight-passed-2563eb)](https://github.com/shalunov/math/actions/runs/49322146320/job/151768416051)

### The hard gap and critical Ohmic law in the original quantum SK model

[Miller and Huse (1993)](https://doi.org/10.1103/PhysRevLett.70.3147) predicted inverse-square decay of the critical local spin autocorrelation. This paper derives it from the original Gaussian many-spin Hamiltonian, proves a hard gap in the local spectrum above the critical field, and identifies the same coefficient in the critical time and frequency laws. The thermodynamic limit precedes the cold limit.

[Paper](quantum-sk-gap-ohmic/paper/SK-Gap-Ohmic.pdf) · [Theorem and verification](quantum-sk-gap-ohmic/). The original-model Lean theorem passed an independent stock-kernel replay, and the public Lean 4.35.0 source build and local Comparator both passed. The hosted Palomar preflight passed. [![Palomar preflight passed](https://img.shields.io/badge/Palomar%20preflight-passed-2563eb)](https://github.com/shalunov/math/actions/runs/50597814178/job/156125803609)

### The predicted pressure corrections for quantum p-spin glasses

The quantum random energy model gives the limiting pressure as the number $p$ of spins in each interaction grows. [Kouraich, Manai and Warzel (2025), Eq. (1.11)](https://arxiv.org/html/2505.02458v1#S1.SS2) asked for a proof of the predicted $1/p$ corrections. This paper proves all three corrections in the strict quantum, unfrozen classical and frozen classical regimes. It also computes the quantum $1/p^2$ term and proves fixed-order volume existence at sufficiently large odd orders in the strict quantum and unfrozen regimes. The system size tends to infinity before $p$.

[Paper](quantum-p-spin-corrections/paper/FiniteOrder.pdf) · [Lean project](quantum-p-spin-corrections/).

**Verification:** The original Lean 4.33.1 build and independent kernel replay verify the exact pressure expansion and the stated volume limits; the Lean 4.35.0 hosted preflight also passed. Fixed odd-order volume existence is proved for sufficiently large orders in the strict quantum and unfrozen regimes; the frozen expansion holds for both volume envelopes. [![Palomar preflight passed](https://img.shields.io/badge/Palomar%20preflight-passed-2563eb)](https://github.com/shalunov/math/actions/runs/50508214852/job/155846516378)

### Minkowski’s product conjecture: eight more dimensions, through 50

In dimension $n$, take a grid generated by $n$ independent vectors whose
cell has volume one. Slide the grid by any amount. Must it contain a point
whose coordinates, multiplied together in absolute value, give at most
$2^{-n}$? Yes through dimension 50, extending the range of the
Ordentlich–Weiss–Klartag working draft from 42. A point does strictly
better unless the grid is rectangular, its edges follow the coordinate
axes, and the origin is at the center of one cell. The proof also bounds the
average squared distance to the nearest grid point by $n/12$ for stable
grids, those in which no smaller-dimensional grid of lattice points has
cell volume below one. Only rotations and reflections of the unit grid
reach that average.

[Lean project](minkowski-product-linear-forms/) · [Remak (1923)](https://gdz.sub.uni-goettingen.de/download/pdf/PPN266833020_0017/LOG_0006.pdf) · [Ordentlich–Weiss–Klartag (2026)](https://www.weizmann.ac.il/math/klartag/sites/math.klartag/files/uploads/Minkowski_42_revised_0.pdf).

Subsequently, [Klartag–Ordentlich–Weiss (12 December 2026)](https://www.math.tau.ac.il/~barakw/papers/minkowski_dec14.pdf) and [Laarhoven (15 December 2026)](https://hexagonmath.org/pdf/2612.01886v3#page=1) posted written claims in all dimensions. Both note that independent verification is incomplete.

**Verification:** Lean 4.33.1 kernel replay of the three results before the module port. [![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000295.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000295&version=1)

### Steiner’s three spheres in a tetrahedron

Can three balls fit inside a tetrahedron, touch one another, and each touch exactly three faces? [The answer is exactly zero, two, or four unordered triples](steiner-three-spheres/), with the count determined by a simple insphere-radius test at the four corners. A separate exact example has rational vertices but none of its four triples is constructible by radicals. The problem dates to Steiner in 1826.

**Verification:** Lean 4.35.0; geometric classification and nonconstructibility. [![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000157.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000157&version=1)

### The cut polytope’s largest inscribed ball touches exactly the triangle facets

The cut polytope is the convex hull of all ways to split a complete graph into two parts. For every $n\ge3$, its largest Euclidean ball has radius $1/(2\sqrt3)$, its center is the all-halves vector, and exactly the facets given by triangle inequalities touch it. This settles two [1992 conjectures of Deza, Laurent and Poljak](https://pure.uvt.nl/ws/portalfiles/portal/1216097/ConeIII.pdf). The proof also gives the sharp signed-weight cut bound and its equality cases.

[Lean project](cut-polytope-inradius/) · [Research note and cubic-time algorithm](cut-polytope-inradius/The-inradius-of-the-cut-polytope.pdf).

**Verification:** [Six Lean theorems](cut-polytope-inradius/VERIFICATION.md) cover both conjectures and the sharp bound. The algorithm and its runtime are not formalized. [![Lean kernel replay passed](https://img.shields.io/badge/Lean%20kernel-replayed-555)](cut-polytope-inradius/VERIFICATION.md)

### The sharp quadratic Golod–Shafarevich threshold

Start with $n$ letters and allow all words in them, with order mattering. How many equations between two-letter words does it take to make all sufficiently long words vanish? [Exactly $\lfloor n^2/4\rfloor+1$](quadratic-golod-shafarevich-threshold/) are needed over every field. The classical Golod–Shafarevich bound rules out fewer; the new construction attains it with at most three terms per equation and the smallest possible total number of terms. This settles Iyudu and Shkarin’s finite-dimensionality conjecture.

[Iyudu and Shkarin, Conjecture 6.3](https://arxiv.org/pdf/1601.00554#page=10) · [Research note](quadratic-golod-shafarevich-threshold/QuadraticThreshold-v5.pdf).

The written follow-up bounds the first vanishing degree at the sharp threshold between the Golod–Shafarevich lower bound $D$ and $D+1$ over every infinite field; equality with $D$ holds for 8, 9 and 15 generators (degrees 12, 16 and 27). See the [proof companion](quadratic-golod-shafarevich-threshold/SharpVanishingDegree.md). This extension is not covered by the Lean or Palomar checks.

**Verification:** [Lean 4.35.0 and fresh kernel replay](quadratic-golod-shafarevich-threshold/VERIFICATION.md), six statements. [![Palomar preflight passed](https://img.shields.io/badge/Palomar%20preflight-passed-2563eb)](https://github.com/shalunov/math/actions/runs/50624449124/job/156209225978)

### Building infinite orbits from finite pieces

A countable group acts by Borel transformations on a standard Borel space. Two points lie in the same orbit if some group element carries one to the other. Can we repeatedly merge finite clusters so that two points eventually share a cluster exactly when they lie in the same orbit? Every stage must be Borel, all clusters must stay finite, and no exceptional points may be discarded.

[The answer is yes](borel-hyperfiniteness/) if the group has a nilpotent normal subgroup and a finitely generated nilpotent quotient. The normal subgroup can have infinite rank, and different transformations can take a point to the same place. This case of Weiss’s 1984 question includes two integer Heisenberg groups combined by a restricted wreath product, beyond both metabelian groups and groups of finite Hirsch length.

[Theorem A](borel-hyperfiniteness/nilpotent-extensions.pdf).

**Verification:** [Lean 4.35.0 proof](borel-hyperfiniteness/Solution.lean); all Borel actions, including nonfree actions. [![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000296.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000296&version=1)

### Flat disks at every scale still don’t make a space finite-dimensional

In this compact subset of Hilbert space, every ball centered on the set with radius at most the set’s diameter contains a solid flat disk with radius proportional to the ball’s radius. The total area in the ball is at most a constant times its radius squared. Yet no map into any finite-dimensional real normed space preserves all distances within a fixed factor. The [Lean proof](hilbert-flat-disks/Solution.lean) shows that even large, perfectly flat pieces at every scale do not give the entire space a finite-dimensional embedding.

[Lean project](hilbert-flat-disks/).

**Verification:** area bound, flat disks and nonembedding. [![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000161.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000161&version=1)

### Positive discrepancy: how many sets can defeat every fair split?

Color a collection of objects red and blue. You want each of several overlapping $N$-element sets to have equal numbers of both colors. Let $f(N)$ be the fewest sets that can make that impossible.

The proof gives an [exact test for every size](binary-determinants-and-positive-discrepancy/#exact-criterion). In particular $f(\gcd(a,b))=\min(f(a),f(b))$ and $f(a+b)\ge\min(f(a),f(b))$. For even $N$, take the first positive integer $d$ that does not divide $N/2$. As $d$ grows, the answer is asymptotic to $2\log d/\log\log d$. This settles the 1987 growth and sum questions and gives the leading constant in Cherkashin and Petrov’s conjecture about growth.

[Lean project](binary-determinants-and-positive-discrepancy/) · [1987 questions](https://math.dartmouth.edu/~carlp/alonetal.pdf#page=10) · [Cherkashin–Petrov](https://arxiv.org/pdf/1706.05539#page=4) · [Research note](binary-determinants-and-positive-discrepancy/binary-determinants-and-positive-discrepancy.pdf).

**Verification:** Lean 4.35.0, seven targets: all sizes and leading asymptotics. [![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-20-000068.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000068&version=1)

### Cube-root approximation and learning of monotone submodular functions

An efficient learner given only random labeled examples approximates a normalized monotone submodular function on most future draws from any fixed distribution. It achieves a cube-root approximation factor in the number of items. Matroid-rank lower bounds show that the exponent is optimal up to logarithms, answering a question of Balcan and Harvey about diminishing-returns functions. A separate result gives one weighted coverage approximation that works on **every** subset.

[Lean proof](submodular-cube-root/lean/Results.lean#L75) · [Statements and verification](submodular-cube-root/lean/) · [Research note](submodular-cube-root/cube-root-learning.pdf).

**Verification:** Theorems 1–3 in Lean 4.35.0, with Theorem 2’s arithmetic and binary bit costs checked in the explicit indexed model. [![Lean kernel replay passed](https://img.shields.io/badge/Lean%20kernel-replayed-555.svg)](submodular-cube-root/lean/checks/fresh.log)

### Binary determinant intervals: every integer in a near-Hadamard range

For every sufficiently large order, every signed integer in a range approaching the Hadamard bound on the logarithmic scale is realized as the determinant of a zero-one matrix. The same integer can be placed in any prescribed entry of the inverse of a separate unimodular zero-one matrix.

[Lean proof](binary-determinants-and-positive-discrepancy/determinant-intervals/BinaryRange.lean#L1409) · [Theorem and verification](binary-determinants-and-positive-discrepancy/determinant-intervals/) · [Research note](binary-determinants-and-positive-discrepancy/binary-determinants-and-positive-discrepancy.pdf).

**Verification:** Theorem 1.3, both matrix witnesses, Lean 4.35.0 and independent stock-kernel replay. [![Lean kernel replay passed](https://img.shields.io/badge/Lean%20kernel-replayed-555.svg)](binary-determinants-and-positive-discrepancy/determinant-intervals/records/kernel.log)

### At broadcast rate two, linear coding works; just above two, it can cost arbitrarily more

A sender has one message for each receiver, and each receiver already knows some of the other messages, with an undirected side-information graph (reciprocal knowledge). The sender broadcasts once, and everyone must recover their own message. If the broadcast needs at most two bits per bit of each message asymptotically, two scalar linear transmissions suffice over every field. But arbitrarily close above two, some problems require arbitrarily many linear transmissions, even when the encoder can choose any finite field and work on long blocks. [Four Lean theorems](index-coding-near-two/Solution.lean) verify both sides of this threshold.

[Lean project](index-coding-near-two/).

**Verification:** four statements. [![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000158.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000158&version=1)

### Counting 4-hypercliques faster than checking every group

Given $n$ vertices and a list of allowed triples, count the groups of four vertices for which all four triples are allowed. Checking each group separately takes order $n^4$ tests. The [Lean proof](https://github.com/shalunov/math/tree/a278822a0854c23c95138be0a7d07393762c6aa5/four-hyperclique-counting) gives a deterministic algorithm that returns the exact count in $O(n^{3.731})$ time in a specified indexed-array model. The exponent improves on the [published $3.957$ benchmark for the related four-table problem](https://arxiv.org/pdf/2611.06813#page=6), without assuming the two cost models are identical. The [Palomar preflight](https://github.com/shalunov/math/actions/runs/49277404694) did not pass: both external proof checkers reached capacity limits without deciding the proof.

**Verification:** Lean accepted the proof; [hosted preflight](https://github.com/shalunov/math/actions/runs/49277404694) did not pass because the external kernels reached their capacity limits. [![Palomar preflight capacity-limited](https://img.shields.io/badge/Palomar%20preflight-inconclusive-orange)](https://github.com/shalunov/math/actions/runs/49277404694)

### Correlated outputs cannot improve pure entanglement production

Several laboratories share copies of an arbitrary mixed quantum state. They want to produce as many copies as possible of a pure entangled target using local operations and classical messages. Could they increase the yield by making each output look right on its own while allowing correlations between outputs? [No](marginal-entanglement-rates/): at the same asymptotic rate, they can make the entire output close to a product of independent target copies. The [Lean proof](marginal-entanglement-rates/TreeStockProof.lean) works with finite-round, finite-outcome local operations and classical communication, without supplied entanglement. The paper’s catalytic, approximate-return and sublinear-quantum-communication extensions are not formalized here.

[Ganardi, Kondra and Streltsov](https://arxiv.org/pdf/2305.03488v1#page=9).

**Verification:** [Local Lean replay and axiom audit](marginal-entanglement-rates/FORMALIZATION.md); main rate theorem in the explicit finite unassisted protocol model; the extensions above are outside the Lean scope. [![Palomar preflight passed](https://img.shields.io/badge/Palomar%20preflight-passed-2563eb)](https://github.com/shalunov/math/actions/runs/49857626377/job/153633735970)

### Abstract rectangles: a 1974 question answered

If every family of subsets of the real line with as many members as there are real numbers fits inside a collection generated by countably many starting sets using complements and countable unions, then every subset of the plane can be generated from rectangles $A\times B$ with arbitrary real sets $A$ and $B$ by taking complements and countable unions. This answers the implication from condition (5) to condition (1) on [p. 28 of Bing, Bledsoe and Mauldin’s *Sets generated by rectangles*](https://msp.org/pjm/1974/51-1/pjm-v51-n1-p04-p.pdf#page=3) for the real line. The new proof handles the case where the size of the continuum is a limit cardinal, meaning it is not the next cardinal after any smaller one. Combined with the earlier successor-cardinal proof, it settles the implication.

[Lean project](bing-bledsoe-mauldin/) · [MathOverflow 258842](https://mathoverflow.net/questions/258842) · [Left to Solve #283360](https://github.com/lefttosolve2/open-math-agents/pull/283360) · [pinned source](https://github.com/shalunov/math/tree/v2026.12.13/bing-bledsoe-mauldin).

**Verification:** Lean 4.35.0-rc2 + independent kernel replay on the prior package. [![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-16-000011.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000011&version=1)

### Gaussian walks: the chance of returning near zero decays as $1/\sqrt{N}$ in the worst case

Start at zero and take steps that are centered Gaussian draws, using fresh randomness each time. The standard deviation is set by a fixed rule that reads your current position and returns a number between 1 and 2. Even if the step-size rule changes abruptly from point to point, the chance of landing within one unit of zero after $N$ steps is at most $C/\sqrt N$, with one constant $C$ for all measurable rules and all $N\ge1$. Ordinary Gaussian steps with a constant standard deviation already attain that order.

[Lean project](gaussian-walk/) · [MathOverflow 476168](https://mathoverflow.net/questions/476168) · [Left to Solve #256469](https://github.com/lefttosolve2/open-math-agents/pull/256469) · [pinned source](https://github.com/shalunov/math/tree/v2026.12.13/gaussian-walk).

**Verification:** Lean 4.33.1 standalone replay on the prior package. [![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000159.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000159&version=1)

### The pseudo-arc: no single way of drawing it in the plane is generic

The pseudo-arc is a compact connected space that can be covered by a chain of tiny open sets, with only neighboring sets overlapping, no matter how small the sets need to be. Yet no connected compact part of it is the union of two strictly smaller connected compact parts, even if those two parts overlap. Can one drawing account for almost all embeddings in the plane, in the sense that a reversible continuous map of the whole plane takes it to each of those embeddings point for point? Embeddings are close if they move each point only a little; “almost all” means the exceptions fit in countably many sets whose closures have empty interior in this space. The answer is no: such a drawing would let every symmetry of the pseudo-arc extend to the plane. At least one point is reachable by a path that stays outside the drawing until its endpoint. The extended symmetries would make every point reachable that way. The pseudo-arc cannot be drawn like that. Lean disproves the universally quantified claim by constructing one model; the classical uniqueness of the pseudo-arc transfers this to every model.

[Lean project](pseudoarc-planar-orbit/) · [Left to Solve #209487](https://github.com/lefttosolve2/open-math-agents/pull/209487) · [pinned source](https://github.com/shalunov/math/tree/v2026.12.13.1/pseudoarc-planar-orbit).

**Verification:** Lean 4.33.1 historical replay; registered Lean 4.35.0-rc2 [revision](https://github.com/shalunov/math/tree/5d7bbf03179be2c951f33814449e92e3f5ecb0a5/pseudoarc-planar-orbit) with identical current proof sources and later toolchain pins. [![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-16-000016.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000016&version=1)

### Graph contractions: grouping with at most three edges out gives a sharp cost gap

Put an array at each vertex of a finite graph without loops. Each edge is a shared index with $n$ possible values. Choose one value for each edge, multiply the array entries those choices select, and sum the products over all choices. Start with all the vertices in one group and repeatedly split a group in two until each group is a single vertex. If there is a way to do this with at most three edges leaving each group along the way, the arithmetic cost grows with exponent at most $25/8$ in $n$. Two triangles sharing an edge attain that exponent. If no such splitting exists, the exponent is at least $27/8$. The gap holds over every field for circuits using addition, subtraction and multiplication, even when they can reuse intermediate results rather than follow the grouping.

[Lean project](carving-width/) · [Graph proof](carving-width/README.md) · [OpenAI matrix formula, result 107](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/107.md).

**Verification:** Direct Lean 4.35.0-rc2 checks, including the matrix formula. [![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000160.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000160&version=1)

### Boolean algebras: the answer changes at countable cofinality

Take a singular infinite size $\kappa$ (a size that can be reached as the supremum of fewer than $\kappa$ smaller sizes). Let $M$ be the supremum of the power-set sizes below $\kappa$, and suppose $\kappa<M<2^\kappa$. Can a Boolean algebra of size $M$ admit a least upper bound for every countable family (the abstract version of a union) and have only point-like countably complete ultrafilters? Such an ultrafilter consistently chooses a set or its complement, with its choices closed under countable intersections; point-like means it chooses exactly the sets containing one atom, a smallest nonempty piece of the algebra. Assume every such choice on the full power set of any set of size at most $\kappa$ comes from a point (the below-first-measurable hypothesis).

Then the answer is yes exactly when no countable sequence of smaller sizes approaches $\kappa$. If a countable sequence does approach it, no countably complete Boolean algebra of size $M$ exists at all. The formalization also proves the Comfort–Hager theorem used to rule it out.

[Lean project](boolean-algebra-cofinality/) · [Left to Solve #256567](https://github.com/lefttosolve2/open-math-agents/pull/256567) · [pinned source](https://github.com/shalunov/math/tree/v2026.12.13.1/boolean-algebra-cofinality).

**Verification:** Lean 4.33.1 historical replay; registered Lean 4.35.0-rc2 [revision](https://github.com/shalunov/math/tree/5d7bbf03179be2c951f33814449e92e3f5ecb0a5/boolean-algebra-cofinality), predating the current compatibility port. [![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-16-000014.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000014&version=1)

### Markov kernels: testing one point at a time is enough

Imagine a countable set of marked points on each vertical line. On each line, choose a probability distribution that varies measurably with the horizontal coordinate: its probability of any fixed Borel set must be a Borel function of that coordinate. Does the probability of landing on a marked point also vary measurably, even though the marked set changes from line to line? The proof shows that you only need to test rules that pick a single point on each line in a Borel-measurable way. A set is Borel if it can be built from open sets by complements and countable unions; a function is Borel if the inputs that land in any open set form a Borel set. The test is whether, for each such point-picking rule, the set of lines where it hits a marked point is Borel. These tests account for every point that can carry positive probability; a countable set of zero-probability points adds no mass. This settles the countable-sections case of the question.

[Lean project](markov-countable-sections/) · [MathOverflow 491880](https://mathoverflow.net/questions/491880) · [Left to Solve #256565](https://github.com/lefttosolve2/open-math-agents/pull/256565) · [pinned source](https://github.com/shalunov/math/tree/v2026.12.13/markov-countable-sections).

**Verification:** Lean 4.35.0-rc2 + independent kernel replay on the prior package. [![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-16-000012.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000012&version=1)

### Weighted coin flips: two cases where beating the average is guaranteed often enough

Give a collection of coins nonnegative weights that add to one. Each coin independently comes up heads with probability $p$, so the average total weight of heads is $p$. When two weights add to exactly $p$, this proof identifies two regimes in which the total beats that average with probability at least $p$.

Writing $A\ge B$ for the pair:

- **A heavier third weight:** $1/4\le p\le2/7$, $B>0$, and a third weight strictly between $A$ and $p$.
- **A bound on the smaller weight:** $1/4\le p<3/10$ and $2p-1/2<B<1-3p$, with no further restriction on the other weights.

Both bounds work for any number of coins and do not count ties. They prove a strict version in these two cases of the [Milojević–Sudakov conjecture](https://arxiv.org/abs/2606.30287), which asks for the same probability bound with ties included, for any positive weights summing to one and $0\le p\le1/3$.

[Lean project](bernoulli-critical-pair/) · [Left to Solve #257734](https://github.com/lefttosolve2/open-math-agents/pull/257734) · [pinned source](https://github.com/shalunov/math/tree/v2026.12.13.1/bernoulli-critical-pair).

**Verification:** Lean 4.33.1 standalone replay. [![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-16-000031.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000031&version=1)

### Boyce’s problem: one five-point pattern cannot produce a counterexample

Two continuous maps from $[0,1]$ to itself can commute (give the same result in either order) and still have no point fixed by both. Take five points $a<b<c<d<e$. Suppose one map sends them to $(c,d,e,b,a)$ and the other to $(e,d,a,b,c)$, respectively. Suppose their composition sends each point no lower on $[0,a]$ and $[d,e]$, and no higher on $[a,b]$ and $[e,1]$. Then both maps must fix the same point somewhere other than the five landmarks. This pattern cannot produce a counterexample, regardless of what the composition does in the two middle intervals or how many fixed points it has.

[Lean project](boyce-five-crossing/) · [MathOverflow 200568](https://mathoverflow.net/questions/200568) · [Left to Solve #269154](https://github.com/lefttosolve2/open-math-agents/pull/269154) · [pinned source](https://github.com/shalunov/math/tree/v2026.12.13/boyce-five-crossing).

**Verification:** Lean 4.35.0-rc2 + independent kernel replay on the prior package. [![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-16-000023.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000023&version=1)

**Verification badges:** An official **Palomar registered** badge links to the public, versioned registration. A **Palomar preflight passed** badge links to a successful public check of the selected project at its pinned revision; it does not claim editorial review or registration. An inconclusive capacity-limited preflight is not a successful verification. A **Lean kernel replay passed** badge links to a local verification record. None is a repo-wide result; the header’s Lean badge gives the root toolchain pin.

## Research notes

See each note for its verification status and related work.

[Transverse zeros of Laurent sums on covers](wronskian-zero-counts/): a written research note on Wronskian zero counts on branched covers and simultaneous exponential equations, with a [companion on meromorphic poles](wronskian-zero-counts/puiseux.pdf). Includes reproducible finite checks; not Lean-formalized.

## Reproduce

Check out the commit you want to verify and run these commands from the repository root.

```sh
cd carving-width  # or another project directory linked above
lake exe cache get
lake build
```

Placeholders in Challenge files state the comparison targets; they are not part of the Solution proofs. For registry verification use the project’s Comparator configuration and [Palomar’s documented preflight](https://submit.palomar-registry.org/llms.txt), not the local build alone.
