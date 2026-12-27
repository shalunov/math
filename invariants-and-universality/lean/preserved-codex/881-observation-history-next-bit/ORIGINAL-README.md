# §8.8.1 · Conditioning the next bit on the observed name and raw prefix

The checked endpoint is `IU881.Freeze.observation_history_next_bit` in
`src/IU881NextBit.lean`. It proves the next-digit conditioning step for
the original binary tape, with the optional known prefix included in
the raw history. The printed definition is in shalunov/math at
`6fcbf322f7427c66d562949b1380a8b2cf5c36c9`,
`invariants-and-universality/Source/InvariantChoice.tex`, lines 3490–3499,
Git blob `2cc034353cd9a50c6549fd7924becdadce71f143`.

The hypotheses are internal AD and the original obstruction in an
arbitrary IU823FO.Model. The endpoint gives the unique NativeFair
graph μ with the conclusions below. The obstruction remains a
hypothesis. The scope ends at conditioning for this one observation.

## Result

Write F for the least-live observation. For a valid internal word h of
length n, write Q_h for the existing limitPrice and [h] for inputCell.
The common Borel set of lawful names has full mass for the pushforward
of μ along F. There Q_h equals the sum of the two child densities.
Each child lies below its parent. One Borel set of full μ-mass works
simultaneously for every history on the tape. On that set Q_h(F(x))
is positive whenever x lies in [h].

The model-coded graph reads a conditional probability q_h(b) on
observation names. For positive Q_h on lawful names its value is the
checked cut ratio of Q_hb to Q_h. The fallback puts mass one at bit
zero. The two entries sum to one everywhere. On lawful names the
product Q_h times q_h(b) equals Q_hb, including at zero denominators.
On inputs the graph reads q at the actual h = Cyl x n and F(x).

For every internal Borel name event E and either bit b the proof gives

    ∫_{[h] ∩ F⁻¹(E)} q_h(b)(F(x)) dμ(x) = μ([hb] ∩ F⁻¹(E)).

The same equation holds with the graph evaluated at the actual prefix.
The result includes the identification of [hb] with the test for the
next actual bit on [h]. All word lengths, indices, rational codes,
Borel rosters, cut values and graphs use the model's own objects.

## Proof guide

1. IU881HistoryFork and IU881HistoryLimit split the raw input cylinder
   inside a fixed observation cell. Cut multiplication and bounded
   cancellation give the finite prediction equation, including empty
   observation cells. Eventual dyadic bounds for the three converging
   prices give the exact equation at the limit.
2. IU881RailEvents and IU881RatioRails construct internal Borel rational
   tests for cut comparison, addition, multiplication and division.
   A positive denominator has quotient above a rational q exactly when
   some rational r above q has a fitting product. The proof uses internal
   countable rosters. IU881LawfulNames applies the limit equation on
   the common convergence set and proves full pushforward mass.
3. IU881HistoryBank tests the readback for each input word against its
   zero-density name event. The original lower integral is then zero
   by its constant upper bound. A single coded roster removes the union
   of all such missed histories. IU881NextVector and IU881NextGraph
   construct the vector and the two tables. IU881PrefixTests decomposes
   each input rail into a disjoint roster of prefix and observation tests.
4. IU881ScaleLower compares both original density integrals on a raw
   Borel event under a pointwise inequality with a bounded constant.
   IU881WeightedTest applies these comparisons to the product formula
   on the lawful names, removing the conull restriction by exact readback.
5. IU881RailLayers and IU881LayerSums code the lower simple sums with
   the original grid, mesh, CutMul and SumTo. IU881WeightedLayers pulls
   each piece back through the actual prefix and name. At depth m the
   lower sum lies below the marked child mass and its error is at most
   2^(-m) times the marked parent mass. IU881BitIntegral turns these
   two bounds into order convergence and equality with the union of the
   cuts. IU881LayerRefinement proves monotonicity by splitting each bin
   into two. IU881FiniteLayers gives the finite indexing, unique piece
   and uniform rounding bound.
6. IU881NextBit assembles the three conclusions bitTables, historySets
   and historyTests and obtains all tested density identities from
   observation_borel_integral_readback. IU881NextAudit records the
   interpreted types, expanded definitions and named axiom reports.

## Frozen inputs

The only direct import from the preceding project is IU881BorelReadback
at shalunov/math `c195871ebc908bf409b4e7f444cafda171c46101`, Git blob
`d6b656b6379d6d9e19c3ca00da423231659bc9d4`. Its upstream source order
is pinned by `1b3da2c9107b4bd004cc51fbe3c63d0f66e61ed4` at
`invariants-and-universality/lean/preserved-codex/881-observation-borel-integral/run/source-order.tsv`.
The original IU881CellSplit and IU881CellRatio are at
`850df2f6e442d987afc5313268ee7e6b58896255`, with respective blobs
`e380324e9769c7cdeba2129b96ced119570640fd` and
`18d57d68e35945f99a109538f52e63d6a195d0ca`.

Providers.tsv gives the ordered 384 proof-provider revisions, paths,
Git blobs, import edges, source and object digests. Platform.tsv records
925 platform modules from Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` and its packages. The checks
verified the frozen source and object hashes before and after compiling
the new modules. Upstream sources and compiled objects are omitted.

## Verification

Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` checked
the 18 proof modules and one audit module with trust zero, warnings as
errors and auto-implicit parameters disabled. Each has a separate
stock leanchecker receipt for that named module. The audit covers
127 theorems, 37 definitions and 3 structures. The endpoint uses only
propext, Classical.choice and Quot.sound.

The original records are in run/receipts. Each strict and kernel record
binds the module source and object, run/inputs.sha256, and the preceding
prefix of run/source-order.tsv. The expanded head and axiom output are
in IU881NextAudit.strict, with a separate named-axioms.txt index.
From the extracted archive root the following checks inspect these
records without invoking Lean.

    sha256sum -c SHA256SUMS
    python3 verify-receipts.py
    python3 verify-chain.py

The original check.sh records the fresh-check procedure. It expects a
directory without a run tree, the pinned toolchain, IU881_SOURCES as a
JSON mapping of provider groups to flat source directories, IU881_MATH
as the Mathlib source root, and IU881_IMPORTS as the colon-separated
absolute search path for the pinned objects.
