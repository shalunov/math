# §17.9.6 · Internal scalar graphs and realized selectors

**Partial result. The relative independence of the printed assertions is open here.**

[Printed statement and proof, lines 5803–5841](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L5803-L5841).
The joint statement is [IU1796.Selector.selectors_17_9_6](src/SelectorReadout1796.lean).
Its full type and the definitions of the component propositions appear in
[the recorded audit](receipts/AuditSelectors1796.log).

## Checked scope

* The ground positive and ordinary isometric Hilbert results enter through
  the existing theorem IU1796.interpreted_presentations_17_9_6. The ground
  cardinal is κ = ℵ_{ω₁}. The face size parameter is θ = ℵ_ω.
* Under GCH the generic assertion holds for every cube filter on a club
  of fragments. Each countable seed extends to a countable such fragment
  with a filter. The projections of the same filter agree on all the
  canonical bits. CommonField and Extended use the same generic G on the
  cube algebra. No ambient cardinal equality is inferred from these facts.
* [CutRelations1796](src/CutRelations1796.lean) and
  [PowerGraphs1796](src/PowerGraphs1796.lean) give genuine names for the
  ordered cut field's operation graphs, including total inverse at zero,
  absolute value and powers at every positive exponent. They read arbitrary
  owned arguments against the donor's quotient values. Improper cuts
  never enter the graphs. The order test retains its first input in the
  last slot. Unary operations ignore the second valid scalar input.
* [WordEvaluation1796](src/WordEvaluation1796.lean) evaluates formal
  rational words using named addition and scalar tables. Labels may
  repeat. [CheckSeminorm1796](src/CheckSeminorm1796.lean) proves that a
  Boolean test on a candidate table reads exactly a rational seminorm
  with the printed midpoint law. [PowerRows1796](src/PowerRows1796.lean)
  builds a single graph name on the donor's internal power index. Each
  rejected candidate is replaced by the zero seminorm. Every valid row
  occurs. [QuotientRows1796](src/QuotientRows1796.lean) constructs the
  separation quotient and proves the rational law there.
* [SpaceSelector1796](src/SpaceSelector1796.lean) supplies an eligible
  completion at every local slot of the list for each represented p > 2.
  This list precedes the quantification over rational presentations.
  Every such eligible completed presentation admits an isometric linear
  equivalence over the cut field to a slot. The equivalence has one graph
  name reading all input and output representatives, by
  [NamedIsometries1796](src/NamedIsometries1796.lean). Completeness refers
  to Cauchy sequences encoded by a single array. The real representatives
  in a countable fragment range only over the represented subfield.
* [WordLimits1796](src/WordLimits1796.lean) reads limits of norms of
  rational words using rational approximants to the scalar. With
  [AlgebraNames1796](src/AlgebraNames1796.lean) this gives named tests for
  ‖x‖ = r and r • x + y = z on arbitrary completion representatives.
  These tests are relative to the domain of valid points. In RealizedFamily
  each host has such tests. A guest can be relabelled on the same dense
  rational space and the very same completed subspace to obtain them too.
  The list name indexes codes, and their realizations are constructed in
  Lean. No arbitrary external function assigning realizations to the
  slots is asserted to be an element of the generic world.
* [OrdinarySelectors1796](src/OrdinarySelectors1796.lean) applies the actual
  IU179.ordinary1795 and its guest comparison. **Conditionally** on the
  ordinary continuum equality and IU179.FaceNumbers in that universe,
  all five classes have reduced ordinary covers on Color (2 ^ κ) and
  each shorter family misses a guest. The selectors choose an index for
  each guest. Distinct entries cannot receive one another in both directions.
  The Banach receiving relation uses real continuous linear equivalences
  onto submodules. The variety and exponent assertions are individual.

## First open transfer

The lower theorem Groups.StreamExclusion supplies a separated integral-word
presentation A, satisfying SectionHost.Presents p.val. To use the selected
Banach hosts against this obstruction requires constructing, for that
witness, an owned rational norm row satisfying the law and a compatible
named topological additive embedding of Points G a into its completion.
The definition of Presents gives pointwise spaces. It does not give a
generic norm row on rational words, or the first map of Groups.ViaSpaces.
The final host-side map and a uniform translation of arbitrary named short
host lists are needed too. The new selector resolves the upper construction
for the presented spaces.

For groups the existing minima concern the owned WTests packages. The
passage from all internal weight-bounded hosts and their families to those
packages, including two-sided completions, remains open. A full interpretation
or faithful syntactic consistency transfer for ZFC is also missing. The
scoped generic model and Conclusion do not discharge the ordinary hypotheses.

## Evidence and replay

The directory src contains every reachable project source verbatim in
module order given by [the manifest](manifest/replay-order.tsv). There are
17 new proof files (1,623 lines, 78,403 bytes), one audit, five directly
consumed public ordinary modules and 162 unchanged providers. The
provider paths and Git identities are included for the public inputs.
The earlier lane is preserved as original sources and evidence, without
recompilation. No binary provider is needed from a private archive.
The original directories contain supporting manifests and receipts, which
can mention earlier audit-only modules outside this import closure.

* Lean 4.35.0 at eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
  Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
  [External pins and hashes](manifest/external.tsv) record all 4,195
  external modules. The original lake lock and toolchain are included.
* The public generic and ordinary donor checkout is shalunov/math
  25a08127b880ccd394e519f2bf9a79f6ecb13a41. The entry blobs are
  9e36b98b3f684e9df7d0325311dce4c12b229fbc and
  27e24359a1835c859f5a18efb80b681af3e3a2b9 respectively.
  All 26 shared public §17.9.5 providers matched the existing source and blob
  identities. The prior public baseline is 20c85d4946d403a572a096174cfb6f3b859b6839.
  [Review metadata](manifest/public-review.tsv) identifies the coverage
  index and other scoped sources read solely to assess the transfer.
* [New receipts](receipts/checks.tsv) cover 23 strict builds and 23 fresh
  named leanchecker processes. [Axiom results](receipts/axioms.tsv) give
  the individual results. AuditSelectors1796 checks all 320 declarations
  in the 22 proof modules built in this pass against propext,
  Classical.choice and Quot.sound. Its environment has 4,379 imports.
* Run `python3 verify.py` for offline integrity, reachability and receipt
  checks. For an optional independent rebuild, use an environment containing
  the pinned Lean toolchain and only the external Lake dependencies on
  LEAN_PATH. From this directory run
  `lake env python3 verify.py --replay-to /absolute/new/output` after
  the locked dependencies are installed and built. This mode rebuilds
  from source in dependency order. The optional full rebuild was not run
  during this incremental check. Each new proof and the audit were compiled
  and separately replayed against the verified existing providers.
