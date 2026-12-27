# Ordered matching §8.9.1 · Oracle mixture and dominance

The manuscript reference is shalunov/math at
6fcbf322f7427c66d562949b1380a8b2cf5c36c9, InvariantChoice.tex,
inv:t:mixed, lines 1369–1378 and the measure at lines 1494–1501.
This component ends at the sampling law and its null-set dominance.

## Endpoints

IU891.Timed.Mixture.oracle_mixture in src/IU891MixtureDominance.lean
takes an arbitrary IU823FO.Model M, its internal AD and a real b.
It gives one internal probability ν on IU862.Native.Bridge.bits M
with the original M.omega. For every e in IU823FO.N M and every
internal ν-null Borel A, native IU881.Fair almost every z avoids A
after encoding IU881.downReal M (IU823FO.join b z) e. This is the
evaluator used in IU891OppositeTest.NullOutputs. The entire
interpretation uses the checked IU891.Timed.structureOf M.

The stronger oracle_mixture_law retains the fairCoin input μ,
the full Borel domain D, the restricted graph g and its pushed law ν.
SamplingLaw records exact agreement on every encoded input in D,
ReadsWords on g, and the actual IU892Transfer.Push. sampling_law
works with a supplied fairCoin μ and its Probability certificate.
mask_mass records the exact dyadic cut of every first-one cylinder.
The result specifies the mixture by sampling and pushforward.
It makes no claim of a separate infinite-series identity in cut arithmetic.

## Proof and source order

1. IU891MixtureCylinder uses coded_envelopes, increment_null and
   inner_null_test for one cylinder preimage. The two names read
   the complement of the closed-union lower bound and a Borel null
   hull of the error, via null_complement_exhaustion and the retained
   name_exhaustion.
2. IU891MixtureChoice selects paired codes by choose_reals. A selected
   code fixes the exceptional set uniquely, giving its internal graph.
3. IU891MixtureDomain uses null_sequence and the exact graph restriction.
   The preimage of each cylinder there is the difference of the common
   domain and its decoded Borel complement.
4. IU891MixtureSampler supplies the actual pairing by interleaving
   decoded reals, with frontTape and backTape as projections. The first
   set position in the mask is computed by the internal minimum, using
   zero if none exists. The sampler uses the original downV and joinV.
5. IU891MixtureLaw applies push_exists and pull_borel on the common
   domain. The complement and the restricted null preimage are both
   avoided by the original native law via null_borel_to_native.
6. IU891MixtureMask identifies the first-one cylinder with the literal
   word having its only set position at e and length S e. Its cut from
   cylinder_mass is positive. If a native conull event missed the cell,
   native_outer_null and BorelSet.outerNull_iff would contradict this.
7. IU891MixtureDominance applies Freeze.fubini to the definable
   two-tape event and takes a good mask in each internal cylinder.
   The index e and the event A are quantified after the single ν.
8. IU891MixtureAudit records the named signatures and axiom checks.

## Verification

The toolchain is stock Lean 4.35.0 and Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679. Original project manifests
and input marks are in pins/. All new modules use --trust=0 and
-DwarningAsError=true. Each has a compiler receipt and a separate
named leanchecker -v receipt in receipts/. Three co-import checks are
recorded under coimport-sampler.strict, coimport-push.strict and
coimport-masks.strict. IU891MixtureAudit.strict includes the explicit
signatures of mask_mass, sampling_law and both final declarations.
The 31 named declarations use only propext, Classical.choice and
Quot.sound, as detailed in evidence/axioms.tsv.

evidence/source-order.tsv gives source order and hashes for the eight
new files and corresponding objects and receipts. The 3,978-module
closure read from installed objects is in evidence/module-order.tsv.
evidence/import-order.tsv binds the providers by repository path,
revision, Git blob and source and object hashes. The retained
IU891RandomHull source is pinned by blob
ca1948a2412595b27a60d9f96e992b3c3efc36b6 and original bundle SHA-256
69f83d5a40cd26185e19dea965eec3216bb1b340c2535b068f050982f50bab1e.
The ten previously unbuilt public modules through IU892PushMeasure
are pinned at cfacdbc92e354d4e8bb69b31e30f2c812b5ec7af. Their original
strict and named kernel receipts are included. No frozen proof was rebuilt.
The inherited IU823Scope option applies only to that retained provider.

evidence/constant-uses.txt reports selected transitive dependencies
of oracle_mixture. These include push_exists, the original Fubini
theorem and downReal. The trace excludes sorryAx, both small-test
arms and the ordered-gate conclusions. The archive omits prior sources
and compiled objects. SHA256SUMS covers every other archive member.
