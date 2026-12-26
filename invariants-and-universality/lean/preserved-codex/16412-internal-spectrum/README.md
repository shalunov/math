# Scope: full spectrum receiver in a supplied Cohen model

This source proves the two spectrum formulas, actual minima with attainment, every prime-restricted guest class, and unrestricted actual hosts in the supplied `IU16410.CohenExtension` satisfying its `Contrast`. The direct `of_omission` theorem needs a still-supplied `DiscreteOmission` in that same model. The generated-pair and fixed-filter statements do not construct the Cohen extension or discharge §16.4.10's open GCH relative consistency, `ExtensionRealization`, metric-model and central omission requirements. It is indexed as a checked scoped receiver, not as an independent model or new numbered result.

# §16.4.12 · Exact spectrum in the Cohen model

[Printed theorem and proof, lines 3792–3815](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3792-L3815) · [Main theorem](src/ExactSpectrum16412.lean#L57) · [Printed assumptions](src/ContrastSpectrum16412.lean) · [Type and axiom record](receipts/audit.log)

The receiver for the extension in the preceding corollary is proved in full.

```lean
theorem printed_16412 (E : CohenExtension.{u}) (model : Contrast E) :
    ExactSpectrum E.extension
```

This is in the namespace `IU16410.Spectrum`. The public type `IU16410.Contrast E` identifies the same extension as [§16.4.10](https://github.com/shalunov/math/blob/71352c78ab42e428b256e842d20e8d7b39210fb0/invariants-and-universality/lean/preserved-codex/16410-scoped/FixedCardinalConsistency.lean). Only its exact-list omission clause is used. The weaker interface `of_omission` takes that clause directly. All other spectrum ingredients are derived from the public Cohen extension or the internal set axioms.

## What the conclusion says

For every internal infinite cardinal λ at most K, the least size of a family of arbitrary hosts of size exactly K is 1 for λ ≤ ℵ₁ and K⁺ for ℵ₂ ≤ λ ≤ K. Both cases cover every guest of size at most λ and hold again for the restricted class at each internal prime p. The two cases are exhaustive. The large branch also proves the internal equality 2^λ = K⁺.

* [Minimum](src/InternalMinimum16412.lean#L29) requires an actual covering family of that cardinality and compares its cardinal with every competitor, including lists indexed by noncardinals. Each [public host list](https://github.com/shalunov/math/blob/71352c78ab42e428b256e842d20e8d7b39210fb0/invariants-and-universality/lean/preserved-codex/16410-scoped/InternalOmission.lean#L16-L28) carries a single internal graph for all its entries. Every embedding is an internal injective homomorphism. [value_iff](src/ExactSpectrum16412.lean#L24) gives uniqueness.
* [literalGuests](src/DerivedProfile16412.lean#L71) requires local finiteness, centrality and size at most p of the least subgroup containing all commutators, and exponent dividing four for p = 2 or p for odd primes. The least subgroup exists by internal separation. The equivalence with the original profile is proved in both directions. No restricted predicate occurs on hosts.
* The small and large branches use the same model operations for power sets, products, ordinals, functions and cardinal comparisons. In particular there is no quantifier over an ambient power set of ground labels.

## Proof map

1. [Internal names](src/InternalNames16412.lean) uses the existing proof `IU16410.ordinarySubsetNames_of_model` for ground K. In the extension a relation connects each subset of K with its ordinary names in the included ground power set of K × Add(ω,K). Each name has a unique read on the supplied generic. Internal choice gives the cardinal bound. Ground GCH, the size of the forcing, and successor preservation give the old successor as an upper bound.
2. [Row diagonal](src/RowDiagonal16412.lean) uses the model's cofinal ω₁-sequence in K. At each index it selects a real absent from that row of the bounded segment of a purported enumeration, and assembles those rows internally. This rules out an injection of the power set of ω₁ × ω into K. The two power bounds yield 2^λ = K⁺.
3. [Group tables](src/GroupTables16412.lean) and [catalogue](src/InternalList16412.lean) separate valid tables on K and put the identity graph on their codes. [Padding](src/EnlargeGuest16412.lean) takes a direct product with the internal symmetric difference group on the power set of ω. [Lower bound](src/InternalMinimum16412.lean#L104) rules out empty competitors using the trivial guest, reindexes any smaller cover by K and applies the exact omission supplied by the corollary. This also proves attainment of K⁺.
4. For the small branch, the countable histories are coded using free actions in the model's symmetric group on K. Regular copies give such actions. [Matching transversals](src/AlignActions16412.lean) conjugates two actions of the same countable subgroup, so [extension](src/ExtendAction16412.lean) fixes all earlier assignments. [Closed actions](src/ClosedActions16412.lean) keeps at most K permutations by choosing representatives of countable product diagrams with prescribed entries and closing through ω₁. Here K^ω = K follows from K = 2^ω. [Copying](src/CopyActions16412.lean) preserves multiplication, freeness, and prescribed values. [Internal recursion](src/InternalRecursion16412.lean) and [the action chain](src/ActionChain16412.lean) put every guest of size at most ℵ₁ into that common family. [One universal host](src/SmallSpectrum16412.lean) takes its generated subgroup, codes the restricted operations, and pads by a direct factor to exactly K. This implements the countable case of the printed history argument.

## Scope of the model construction

There is no further premise for the spectrum in an extension supplied with the public contrast. The old conditional external receiver and its countable-ground obstruction remain unchanged. The transitive module list includes the public module TraceRealization through the ordinary-name import. Its only reachable declaration under that namespace is `condition_of_generic`, proved directly from membership in the generic and injectivity of inclusion. Its type is the first check in the audit. Neither the trace structure nor full external representation occurs in the proof closure.

[Generated-pair and fixed-filter adapters](src/ExactSpectrum16412.lean#L63) keep the original generic and the published relation-name interface. The former uses the model-internal omission theorem as an input. For a prepared countable GCH ground and specified generic filter the first missing construction is the public `IU16410.ExtensionRealization`. One also needs the internal omission input if starting without the preceding contrast.

[The consistency adapter](src/ContrastSpectrum16412.lean) applies the published [fixed_cardinal_contrast_16410](https://github.com/shalunov/math/blob/71352c78ab42e428b256e842d20e8d7b39210fb0/invariants-and-universality/lean/preserved-codex/16410-model/src/FixedResult16410.lean#L27) and keeps its actual witness. It retains that endpoint's four outstanding inputs, namely the GCH preparation from consistency, extension realization, internal metric inputs and internal central omission. Existence from ConZFC alone remains conditional. No forcing truth theorem or new consistency assumption is introduced here.

## Verification and reuse

* [Pins](receipts/pins.txt) bind the complete printed source and exact line slice. The public Lean revision is 71352c78ab42e428b256e842d20e8d7b39210fb0. [stock.tsv](stock.tsv) gives each reachable public module, its path relative to invariants-and-universality/lean, SHA-256 and Git blob. [objects.tsv](receipts/objects.tsv) records the authorized public build inputs. The archive carries only the new project sources, verification clients, manifests and receipts.
* [modules.txt](modules.txt) lists the 27 production modules in import order. [declarations.tsv](declarations.tsv) records module, line, kind and full name. [strict.tsv](receipts/strict.tsv) records module, source SHA-256, object SHA-256 and exit status, including the audit client. [named.log](receipts/named.log) records each explicit leanchecker target.
* [Kernel16412.lean](Kernel16412.lean) starts with just the public roots, rejects duplicate, unsafe, partial and axiom declarations, reads the new modules as data and submits all 248 declarations together for Lean kernel replay. [kernel.log](receipts/kernel.log) records the outcome. This is a second invocation of Lean's kernel in a separately constructed environment. The public proofs are imported. [Summary](receipts/summary.txt) lists the measured counts. [external.txt](external.txt) records direct external imports. No third-party verifier is claimed.
* [axioms.tsv](receipts/axioms.tsv) covers all production constants including generated helpers. The audit rejects every dependency outside propext, Classical.choice and Quot.sound. [imports.tsv](receipts/imports.tsv) contains the actual imported modules and direct module edges. The three additional TSVs named for endpoints give their reachable project declarations and direct project dependencies, including constants in types as well as proof terms.
* To reproduce, use Python 3, Lean 4.35.0 on PATH, the public checkout with both print and Lean commits available, and the matching Lake project with dependencies built. Supply the authorized directories containing the public objects from stock.tsv. The script checks the pins, isolates those inputs, and builds the new modules in an empty directory. The output directory must be new or empty.

```sh
sha256sum -c SHA256SUMS
python3 replay.py --public /path/to/math --cache /path/to/math/invariants-and-universality/lean \
  --objects /path/to/public/objects --output /path/to/new/receipts
```

The original public model import order, endpoint, compiler/stock named checks and 248-constant independent kernel trace are preserved. Large reconstructed dependency inventories are not duplicated here. No optional untargeted process is counted or verification replayed.
