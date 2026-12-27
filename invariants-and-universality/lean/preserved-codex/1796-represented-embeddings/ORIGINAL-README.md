# §17.9.6 · The integral obstruction and ordinal lists

**Partial formalization. The printed relative independence remains open.**

The [printed corollary and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L5803-L5842)
are identified in [the manuscript manifest](manifest/print.tsv).
The new endpoint is **IU1796.WordHost.embeddings_17_9_6** in
[EmbeddingReadout1796](src/EmbeddingReadout1796.lean). The statement,
its main component definitions and dependency checks are recorded in
[the Lean audit](receipts/AuditEmbedding1796.log).

## What is proved

* The original ground positive implication at κ = ℵ_{ω₁}, ordinary conditional
  negative implication and unconditional real isometric result for p = 2 at
  each infinite density bound come from the unchanged
  [Selector.selectors_17_9_6](src/SelectorReadout1796.lean).
  The ordinary negative implication still requires κ = 𝔠 and
  IU179.FaceNumbers κ fixedTheta in the same universe.
* With GCH, each countable seed extends to a countable hull admitting a
  cube filter. On a club of hulls the assertion holds for every such filter.
  The paired projections agree on the canonical bits. The same cube generic
  G is used for the field, powers, spaces, groups and ordinal lists.
  The [existing model](src/IUPrintedMissingFaceTables1794.lean) gives
  internal power and size statements. These do not identify external
  cardinalities of countable hulls with κ or its power.
* [LocalTables1796](src/LocalTables1796.lean) restricts every packing to
  the support without changing its energy. The admissibility of each
  relevant nonsingleton piece can be decided by a face bit. This gives
  local determination of every rational length in the concrete construction.
  [PackingFrame1796](src/PackingFrame1796.lean) fixes a common labelling
  and pulls back the actual packing norms. The same integral words have the
  same lengths. [ReadWords1796](src/ReadWords1796.lean) realizes the rational
  cuts simultaneously and proves the midpoint law.
* [IntegralEmbedding1796](src/IntegralEmbedding1796.lean) maps each integral
  zero-distance class to the image of its rational word in the completion.
  Its single owned graph reads all stream representatives. The map preserves
  multiplication in additive notation, is injective and is a topological
  embedding with exact preimages of the specified balls. For each internal
  p > 2, a rational 2 < q < p suffices for the obstruction. The previously
  checked monotonicity, quotient, scalar extension and limit results yield
  the printed Clarkson inequality at p on the represented completion.
  Completeness here concerns internally coded Cauchy sequences.
* [EmbeddedLists1796](src/EmbeddedLists1796.lean) places this map on an
  omitted witness chosen against any shorter named list of group packages.
  The map and the selected obstruction use the same word classes. Composing
  through a named linear subspace isomorphism and a named target embedding
  would contradict omission.
* The independent argument in [ExcludedRows1796](src/ExcludedRows1796.lean)
  works directly for presented Banach targets. It requires no target embedding
  into a separate group package. Boolean partitions select dense approximants
  to the images of the generators. The two continuity radii and the norm of
  the sum of those approximants would recover all bits of a row, contradicting
  the existing Boolean missing-face theorem. The bound applies even to named
  additive topological embeddings. A named subspace isomorphism gives such
  an embedding by inclusion.
* [DiagramRows1796](src/DiagramRows1796.lean) computes a row from each full
  rational diagram by evaluating formal words against the named addition,
  rational multiplication and norm tests. [LeastDiagram1796](src/LeastDiagram1796.lean)
  proves the upper cover and failure of every shorter cover for the represented
  class. No list of ground host realizations is assumed in the lower argument.
  For an arbitrary single list name and a smaller index, the guest precedes
  all entries, presentations interpreting those entries and named maps.
* [OrdinalLists1796](src/OrdinalLists1796.lean) changes from enumerated
  keys to checked von Neumann ordinal keys using the Boolean maximum
  principle. OrdList checks existence and uniqueness on that domain.
  [OrdinalBanach1796](src/OrdinalBanach1796.lean) and
  [OrdinalGroups1796](src/OrdinalGroups1796.lean) give one long graph
  on (2^κ).ord and omission for each named graph on each represented
  smaller ordinal. The group statements use the earlier WTests classes for
  metrizable, metrizable abelian and abelian groups and each internally coded
  nontrivial variety. Banach targets use the same cut field for every
  represented exponent above 2. The two Lean universes of presentations are
  handled separately. The graph name codes the diagrams. The realizations
  of those diagrams are quantified over in Lean.

## Remaining semantic transfer

The first missing implication is the passage from an arbitrary internal
family of eligible structures and maps, in the language of set theory,
to these owned diagrams or group packages with equivalent embeddings.
For Banach spaces one must obtain dense rational enumerations internally
and identify the given complete objects and their maps with the named
stream completions and graphs. The reverse reading of a named construction
must verify the literal internal structure predicates. For groups one must
also reconcile dense bases, two-sided completions, identity laws and
embeddings with the general group objects, including arbitrary abelian
topological groups. The bounds proved here apply to the represented classes.

There is separately no full ZFC interpretation or finite syntactic forcing
transfer here. A club of generic fragments does not prove relative
consistency. No assumption identifying ambient face numbers with the
internal size calculation is made.

## Reproduction and evidence

* Lean 4.35.0 at eb6cafb7290e8bd5f2937522d8d804f58f02bafc and Mathlib
  56a005855ea17e0b0958f73ec801ae140b0a1679. The locked external packages,
  source hashes and object hashes are in [external.tsv](manifest/external.tsv).
* The full [project manifest](manifest/replay-order.tsv) gives the ordered
  module names, direct imports, provider paths, Git identities, byte and line
  counts and SHA-256 values of source and object. It includes 184 unchanged
  providers, 27 new proof files (1,925 lines, 94,722 bytes) and one new audit.
  All 4,195 reachable external providers were checked against their hashes.
  All sources in the project closure are plain Lean files under src.
* Public providers use shalunov/math at 20c85d4946d403a572a096174cfb6f3b859b6839
  and 25a08127b880ccd394e519f2bf9a79f6ecb13a41. The latter supplies the
  generic §17.9.4 entry 9e36b98b3f684e9df7d0325311dce4c12b229fbc and ordinary
  §17.9.5 entry 27e24359a1835c859f5a18efb80b681af3e3a2b9.
  The preceding selector delivery had SHA-256
  89e5c0a3ed4777bd0776d76ac454585c56eebaa50fb7a9b14b94cd8378445500.
  Its source providers and objects were retained without recompilation.
  Original evidence under original includes historical audit references
  outside the new dependency closure.
* [Checks](receipts/checks.tsv) record 28 strict compiler runs and 28
  fresh named leanchecker processes. [Axiom checks](receipts/axioms.tsv)
  list 80 new named results and four reused endpoints. The new audit also
  traverses all 253 declarations in the 27 new proof modules and rejects
  dependencies beyond propext, Classical.choice and Quot.sound.
* Run `python3 verify.py` from this directory for offline checks.
  For a separate full rebuild in the pinned environment with only the
  external dependencies on LEAN_PATH, run
  `lake env python3 verify.py --replay-to /absolute/new/output`.
  The receipts in this delivery are incremental. Each new file was built
  and replayed against the preserved dependency objects.
