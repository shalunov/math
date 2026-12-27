# §8.8.1 · Discrete posterior for a single coordinate flip

The principal theorem is `IU881.Freeze.observation_flip_posterior` in
`src/IU881ObservationFlip.lean`, Git blob `8d887176a647fdeff6f54fc04b62e0c7d057d1d5`.
It works in an arbitrary `IU823FO.Model` under `AD M` and `obstructs p G B`.
One unique NativeFair law μ supplies the original event kernel and every
internal flip coordinate n. The fixed-data form is `discrete_posterior`.

## Scope

For F the original least-live observation and T the coordinate flip at n,
the Borel set where x and Tx both have live pieces has μ-mass one. On it
the two observed names are mutually Turing reducible and the selected
index is the least program satisfying Tagged with tag zero. The index is
zero off that set. The disjoint internal Borel roster J_j of its fibers
covers the whole raw tape.

For each raw prefix h let D_h(y) be K_y([h]) and N_hj(y) be K_y([h] ∩ J_j)
for the original event kernel. The internally coded R_hj(y) is N_hj(y)/D_h(y)
at positive D_h(y). At zero all N_hj(y) vanish and R_hj(y) is one at index
zero and zero elsewhere. The model countable cut sum over j equals one
at every name y. For valid prefixes the equality of D_h with historyQ
is asserted on kernelNames. For every actual observation Borel E,
`flip_tested_posterior` proves

    ∫_E D_h(y) R_hj(y) d(observedMass d)(y) = μ([h] ∩ J_j ∩ F⁻¹(E)).

The separate unweighted integral of R_hj(F x) on the raw history event
[h] ∩ F⁻¹(E) would require a layer-by-layer change of measure using D_h.
The scope ends with the weighted identity. The full observation-change
lemma and numbered §8.8.1 remain open here.

## Proof route

- IU881FlipPull proves raw and lifted Borel pullbacks and preservation of
  the same law. Tail equivalence gives equality of degrees after adjoining
  p. Consistency and the live readout give the two reductions.
- IU881FlipWords and IU881FlipBank split joined words at the internal even
  and odd lengths, then pull each cylinder back to two prefix tests. The
  certified open bank and all_stages_iff implement the internal quantifiers.
  IU881FlipRoster builds the index graph and disjoint roster. IU881FlipRecovery
  applies the existing certified recovery on the live pair.
- IU881FlipLive compares strict rational tests of the lifted translated
  law with the native cut at the actual pullback via lawLift_app. Budget.cover
  applied to the lifted missed-live set gives arbitrarily small covers.
  Choosing the internal mesh at the denominator of each positive rational
  excludes that rational from the missed-live cut. Complement and flip
  invariance give flip_core_full.
- IU881FlipPosterior and IU881PosteriorGraph give the ratio, exact product,
  zero branch, internal table and joint Borel rational tests. IU881PosteriorSlices
  and IU881PosteriorSum slice the roster by the raw history and scale finite
  partial sums by D_h. A product witness in the increasing cut union belongs
  to a finite stage. Positive cancellation gives normalization. Internal
  induction handles the point mass separately.
- IU881FlipTest uses the marked clause of observation_tested_event with
  the exact product equality. It also proves convergence of the tested sums.
  IU881ObservationFlip packages the assertions. IU881FlipAudit checks the
  heads and their axioms.

## Inputs and evidence

Lean 4.35.0 commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` were used.
Providers.tsv records 659 modules in dependency order with shalunov/math
revisions, paths, Git blobs, source and object SHA-256 values and imports.
The 425 existing dependencies were reused. The 234 additional public
dependencies in group add supplied the ordinary import cache.
Platform.tsv records 925 pinned platform modules. All input hashes
matched before and after the new checks.

The direct tested-event provider is IU881EventIntegral at revision
`20ba16cae93478f347fd2330900ad6e127cbdc76`, Git blob
`8d93d09429e04e66dd7c8ee557bc712ce2575b97`.
The manifest also pins IU862FairOrbit, IU222Flip, IU222CertifiedBorelBank,
IU222CertifiedBorelIndex and IU891BudgetUnion. The archive contains only
the new source delta, checks, manifests and receipts. Import caches are
external.

The original run/source-order.tsv links each source to its object and
imports. Each strict and separate named kernel receipt binds the input
ledger and the source-order prefix in force at that step. Strict compilation
used trust zero, warnings as errors and disabled autoImplicit. Stock
leanchecker ran once per named new module. IU881FlipAudit.strict contains
the head and axiom output. named-axioms.txt records all 94 declarations,
including 69 theorems. The only axioms used are propext, Classical.choice
and Quot.sound.

Verify the extracted evidence without Lean with these commands.

    sha256sum --check SHA256SUMS
    python3 verify-receipts.py
    python3 verify-chain.py

For independent compilation use a fresh directory containing the inputs
and scripts with no run directory. Set IU881_SOURCES to a JSON object
mapping each provider group to its flat source directory, IU881_MATH to
the pinned Mathlib source root, and IU881_IMPORTS to the colon-separated
absolute object roots including the platform dependencies. The checker
requires the recorded object hashes and one occurrence of each module.
Run bash check.sh in that fresh directory with the pinned toolchain.
