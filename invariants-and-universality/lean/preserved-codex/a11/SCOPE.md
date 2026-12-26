# Appendix A.1.1 — Grebík–Higgins Question 6.1

The source is [the pinned public TeX](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/iu-viii-appendix.tex#L20-L225), label
`new:app:gh61`. The statements in lines 20–30 have three clauses.
The entry point is `IUA11.appendix_A_1_1` in `src/IUAppendixA11.lean`.
The same file proves `IUA11.degree_three_family` and
`IUA11.nice_phi`. The importer `src/AuditA11.lean` combines the numbered
endpoint and the single-family statement as `IUA11.full_number`.

## What the three clauses say in Lean

1. Fix any one uncountable standard Borel space Y throughout the reduction.
   `Sigma12Complete (Target Y)` includes both the boldface upper bound
   and Borel many-one hardness for every boldface Σ¹₂ subset of every
   Polish input space with its Borel σ-algebra. `Sigma12` is projection of a
   coanalytic set along Baire space. The ambient code space is the countable
   product of discrete copies of ℕ indexed by finite lists of naturals.
   In `IUGHGraphCode`, `Good` requires validity and exact agreement of
   the input relation with the simple graph on Y. Consequently a diagonal
   entry or an asymmetric entry disqualifies the original code. Local
   finiteness and the single bound across a given graph's vertices are
   both explicit in `Target`. The bound can vary between graphs.
2. `ForestHardness Y 3` supplies measurable valid codes, jointly measurable
   adjacency, a finite Borel equivalence exhaustion of connectivity for
   each graph, acyclicity, local finiteness and degree at most three.
   On a positive instance the Borel asymptotic dimension is at most one.
   On a negative instance every finite dimension fails. The additional
   theorem `degree_three_family` fixes **one** such family on Y, indexed
   by the reals in Baire space, with one complete index U and equality
   of U with the preimage of the target. It uses the explicit shift
   witness. There is no forest or hardness hypothesis on these results.
3. `GeneralClause` takes an arbitrary locally finite hyperfinite Borel
   forest of infinite Borel asymptotic dimension on X. `GH.Exhaust` and
   `GH.Borels` express an increasing sequence of Borel equivalence
   relations with finite classes whose union is exactly connectivity,
   together with Borel adjacency. The countable forest bound implies X
   is uncountable. For fixed coordinates e from X onto Baire space times X,
   `Reduction.identity` identifies the graph at parameter t exactly with
   `fibers G e (C t)`. The endpoints must have equal first coordinates,
   both images must lie in C t, and their second coordinates must be
   adjacent in G. Thus each copy is induced and the remaining points
   are isolated. The coordinate map is independent of t. In fact
   `forest_reduction_on` works with any fixed measurable equivalence
   before the input set is chosen. `Reduction.joint` asserts joint
   measurability of the sets of vertices. `dim_iff` applies without
   any common degree bound. `Reduction.degree` inherits each available
   bound k, which also gives `target_iff`.

## Proof map

* **Metrics and component tests.** `GH.Near` uses extended graph
  distance. `GH.F` is the finite chain relation inside a set with
  successive distances measured in the specified graph. `Dim` asks for
  Borel covers with one uniform diameter bound at each positive
  integer radius. `ASI` asks for finite chain classes at each such
  radius. Over a finite cover, assigning each point to the first
  applicable set gives a Borel partition and can only shrink the
  original chains. `slice_fin` and `fibers_fin` identify the relevant
  chains in induced sections and closed copies.
* **Coding and upper bound.** `IUGHCode` gives a well-founded tree
  code with generators at successor labels and complement of countable
  union at zero. `assignment`, `unique_rule`, `eval_analytic` and
  `invalid_analytic` justify evaluation. `codeExists` and
  `sectionCodes` give all Borel sets and uniform Borel section codes.
  `AP.sections` evaluates a measurable family of valid codes. In
  `IUGHChains` and `IUGHCertificate`, an injection of ℕ into one
  chain class witnesses infinitude and a finite injection witnesses a
  cardinality violation. In `IUGHUpperTest`, failure of adjacency
  validity, degree or proposed covers admits analytic witnesses.
  `IUGHCapacity` bounds the size of balls uniformly in the bounded
  degree case and converts a class-size bound into a diameter bound by
  counting first visits. `target_iff_accept` and `target_upper`
  implement the existential projection of the coanalytic test.
* **Certificates and choice.** `profile_codes` uses the public
  `positive_induced_partitions` and joint section codes for four
  colors at all positive scales. The metric in `Phi` is the induced
  graph metric, and `phi_analytic` proves analyticity of failure.
  The public `closed_domination` supplies the Borel family defined
  by absence of an eventually dominated witness in a closed section.
  `nice_phi` gives the analytic family of successful certificates.
  `Choice.hard` proves the required Todorčević–Vidnyánszky choice
  transformation for these data. It uses a closed presentation of
  Borel tests with Borel witness lifts, digitwise diagonalization
  against all measurable selectors, and well-founded tree rank
  comparison. For a positive input it picks one least-rank witness
  and uses `measurable_sim` for that fixed source. On a negative
  input a putative measurable selector at its own diagonal code
  would force a well-founded witness. `exists_completeIndex` gives
  the single universal real index.
* **Geometry of the copies.** `forestDim` moves the ordinary two-color
  forest bands to finite chain classes by Borel choice of a finite
  pattern and merges the layers at successively larger scales.
  `dimASI` constructs a two-set finite-component cover from finite
  Borel dimension via recurrent separated covers. `selector_dim`
  assembles a measurable selector into a global cover and, conversely,
  codes the sections of global covers simultaneously. The argument
  never infers a uniform diameter from unrelated bounds on individual
  fibers. `fibers_hyperfinite` intersects the original approximants
  with actual reachability in the new graph.
* **Explicit fixed witness.** The three labels on edges in a binary
  sequence graph define the shift on labelled tree homomorphisms,
  following the witness method of Brandt et al., *On Homomorphism
  Graphs*. Word cancellation and rerooting define its edges. Projection
  of trails proves acyclicity and injectivity of evaluation at the
  root on each component. Tail agreement restricted to connectivity
  gives increasing finite Borel classes. `IUGameDet` uses the public
  LeanPool formalization of Borel determinacy for a full game.
  `Game.bob_baire` uses an auxiliary game to obtain generic winners.
  Parallel play and gluing give a monochromatic edge for every Borel
  three-coloring. Finite Borel dimension would imply a two-set ASI
  cover and then a Borel three-coloring via `forest_three_color`.
  The supplied `Shift.fixed_forest` therefore proves all the
  properties used by the reduction.

## Scope of reuse

The five supplied originals retain their exact UTF-8 bytes including
their trailing line feeds. The previously unavailable part is an
independent Lean formalization with the requisite native interfaces.
The 42 new proof modules and separate importer have their own hashes.
The public modules are reused unchanged from the original repository selectors in `selectors.tsv`, not copied into this release. The exact source, literal imports and
order are recorded in `sources.tsv`, `imports.tsv` and `order.txt`.
