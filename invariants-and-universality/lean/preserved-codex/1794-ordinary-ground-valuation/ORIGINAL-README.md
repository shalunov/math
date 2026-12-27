# Ordinary valuations for the missing face tables

The proof endpoint is `IU1794.Extension.Internal.Ordinary.ordinary_sets_17_9_4`
in `src/IUOrdinarySets1794.lean`. It proves the two branches over the club of
ground fragments of the original §17.9.4 development. It does not close the
printed assertion for arbitrary full forcing extensions. No numbered credit
is claimed.

## What the new extension means

* The ground `base M` consists of the recursive old values of all surviving
  small pre-sets. Membership descends inside it by `Closed.down`. The conditions
  are the checked ground keys of the original poset. The code `orderSet M P`
  orders exactly these keys by the original order. `present_filter` identifies
  it with the ground value of the coded order.
* In `SetGeneric1794`, `SetGeneric V C R g` requires a nonempty upward closed,
  directed subset of C meeting every D in V with D a dense subset of C.
  `recover` proves that **each** such g for these grounds gives a filter
  on the original conditions. It uses actual dense-set codes. In the reverse
  direction `present_filter` builds a generic set from each filter. No
  genericity is assumed for an unrelated Boolean algebra or a different poset.
* `SetValuation1794` defines `evalAt C g` by well-founded recursion through
  entries that are ordered pairs with second coordinate in g. `byNames V C g`
  collects these values on the hereditary C-names of V. Both definitions use
  only sets. The only equality of pre-sets claimed throughout is extensional
  equivalence unless Lean equality is explicitly displayed.
* `agree` proves coincidence of this set valuation with the condition-filter
  recursion on every pre-set. `byNames_eq` identifies the ordinary universes.
  `Chart.val_encode` expands the original Boolean weights into ground sets of
  condition pairs. `Chart.eval_read` gives the reverse interpretation on
  each owned old pre-set. `Chart.range` and `Link.same` prove both inclusions
  of the ranges and agreement with the earlier collapse. `Bridge.same`
  supplies the actual chart and valuation for the given g. In particular
  agreement on the whole domain is a conclusion of the proof.
* `Evaluation` and `Reflection` give equality, membership, ordered pairs,
  products, function spaces, powers, keyed graphs, all decoder inputs,
  individual runs and rows and arbitrary mixed-length arrays and families.
  A single assignment graph supplies the labels for the entire table.
  `Exact` tests every shorter ordinal and produces an omitted table for
  each internal array. Its upper bound gives both an array and a family.
* `Minimum M V κ θ` in `SetMinimum1794` states the result directly for V.
  Here V is `byNames (base M) (axisSet M P) g`. The comparison maps lie
  in V. Its reals and subsets are full relative to V. Its power ordinal
  is initial in V and bijective there with its power set of the old κ.
  `HasContinuum` quantifies over an actual set and a bijection in V.
  `real_test` proves equivalence with the calculation on the named reals.
  The same R and the same V work simultaneously for every finite n ≥ 2.

## Branches and remaining scope

The exact print is lines 5689–5720 of the manuscript in `manifests/print.tsv`.
For the GCH jump the old κ is aleph indexed by omega-one, and θ is aleph
indexed by omega. For strong limit singular κ of uncountable cofinality μ
the bound is the ground θ = beth-omega(μ). `BySets ... false` uses the exact
partition count and requires the ordinary continuum premise. It only bounds
the axes by the size of the old θ. `BySets ... true` for Cohen forcing
proves that premise and initiality of θ. `CohenColumns` reads the reals
from literal graph bits in the original Add filter. The previous
`Full.face_domain_17_9_4` is imported and applied unchanged.

The first remaining scope gap is the quantifier `∀ᶠ M in club` in `BySets`.
It gives all ordinary set-generic extensions of the indicated transitive
grounds, with existence on countable members. It gives no interpretation of
an arbitrary full ground and its chosen generic by one of these fragments.
For example the old ordinal objects are `segment M κ` and
`segment M (2 ^ κ)`, presented by traces of their ground orders. Replacing
them by the ambient ordinals and replacing internal arrays by all external
arrays would change the assertion.

At the level of nominal types a full-model comparison would first need
a common ordered carrier and the same generic, with an interpretation that
takes ordinary ground names and their values to the full-model names and
values and covers that model's graph spaces. At the newer public pin in
`manifests/public.tsv` the §17.7.2 theorem in
`preserved-codex/1772-relative/IU1772Forcing.lean`, line 110,
uses `P : IUActualGroundForcing.InternalForcing M` for `M : ZFSet` and
`G : Set P.Conditions`. The §16.4.10 predicate in
`preserved-codex/16410-native-quotient-truth/CohenQuotientTruth16410.lean`,
line 26, uses `F : GenericFilter V` for `V : ZFCModel.{0}` with its own
`V.AddCondition`. Neither supplies that identification. The imported
`ActualSecondSignedDTwo` itself declares the root PSet type. The Mathlib
ZFC hierarchy has its own declaration under that name. No cross-import or
identification of the two hierarchies is assumed here.

## Source order and receipts

Only the new normal Lean sources and the new audit are included. The
concatenation of the 17 proof files in `order` is 79,235 bytes with SHA-256
`03ac89d9b0bbef50f1a73a5ca257e4ef0ec111e73e6531fd645491a1240cdfdf`.
Appending `src/AuditOrdinary1794.lean` gives 88,266 bytes with SHA-256
`f70133adf5f9f433a3975f66e0c09c8cf35960fec4e23e52d8d3c49e287538d6`.

Use Lean 4.35.0 with the package commits in `manifests/packages.tsv`.
The 83 project providers are identified by literal paths and Git blobs in
`manifests/public.tsv` relative to shalunov/math. Use the row's pinned
commit for each path. Their order is topological. The earlier audit files
are excluded. `manifests/closure.tsv` records all original source and object
digests in compiler order. `manifests/imports.tsv` lists the direct project
imports. `manifests/bindings.tsv` binds each new source to its object. The
original receipts include the unchanged six-file digest and proof of source
and object checks in `verified/provider-check.log`.

For a replay, put the exact providers and dependencies on LEAN_PATH, create
empty clean and verified directories in a separate working copy, and run
`bash strict.sh`, `bash named.sh`, then `bash audit.sh` from its root.
The first runs strict trust-zero compilation and a named full fresh replay.
The second runs named individual replays. The audit prints the axiom reports,
the literal endpoint types and the entire imported inventory. Each new
strict proof log is empty on success. See `verified/strict.tsv`,
`verified/named.tsv`, `verified/fresh.tsv`, `verified/audit-status.tsv`
and the corresponding original logs. The audit file is the final source
after the 17 lines of `order`. The proof files contain no audit commands.
`inventory.py` records the original local provider verification procedure
with the original workspace roots. `receipt.py` checks the compiler reports
and generates the new source manifests. SHA256SUMS covers every other file
in this delivery.
