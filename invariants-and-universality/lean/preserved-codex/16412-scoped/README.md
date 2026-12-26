# Theorem 16.4.12 · Exact spectrum in the Cohen model

**Conditional on the extension data from Corollary 16.4.10.** The endpoint is
`InvariantsUniversality.CohenSpectrum.printed_16412_exact_spectrum`
in [CohenSpectrum16412.lean](src/CohenSpectrum16412.lean).
Its only mathematical input beyond the parameter K is `E : CohenExtension K`.
No construction of E or proof of relative consistency is claimed.

[Printed statement and entire proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3792-L3815)
· [Original extension](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3779-L3784)
· [Public Lean base](https://github.com/shalunov/math/tree/c8d7e682408dd48e43a24a49ef3981f61e7d7392/invariants-and-universality/lean)

The TeX label is `uni:mbg:spectrum`. The full TeX file has Git blob
`3405598aa5649ec089a6998847d2ebdaf4b58f4c` at both revisions.
The Lean pin is `c8d7e682408dd48e43a24a49ef3981f61e7d7392`.
The project uses Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)
and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Mathematical scope

For each infinite λ ≤ K, both host numbers are 1 if λ ≤ ℵ₁ and K⁺ if
ℵ₂ ≤ λ ≤ K. The second equality holds separately for each prime p.
[HostCount](src/CohenHosts.lean) quantifies over actual families of groups
of size exactly K, admitting an injective homomorphism from each eligible
guest of size ≤ λ. The predicate acts on the guest alone. The restricted
predicate in [CohenBounds](src/CohenBounds.lean) requires local finiteness,
the derived subgroup contained in the center and of order at most p, and
an exponent dividing four at p = 2 and dividing p otherwise. The theorem
`least_spectrum` proves attainment and minimality. The two ranges exhaust
all cardinals by `branch_cases`.

| Printed lines | Lean argument |
|---|---|
| 3792–3804 | `HostCount`, `groupNumber`, `uAll`, `primeGuests`, `uPrime` and the printed endpoint |
| 3806, lower bound | `cof_at_K`, `singular_at_K`, `large_lower`. The imported §16.4.7 theorem `locally_finite_group_omitted_by_small_list` uses the §16.4.8 common killed element and the §16.4.6 graph obstruction. `ClassTwo.commutator_in_center` gives literal centrality. The critical guest has size ℵ₂. The metric corollary §16.4.9 is unnecessary for abstract hosts. |
| 3806, subset count | [CohenNames](src/CohenNames.lean) counts ground Boolean names on K using the ground power set of K × Add(ω,K). Finite graphs bound the forcing size. Ground GCH and preservation bound that old power set by K⁺. Monotonicity handles λ ≤ K and König's theorem gives equality on the upper branch. |
| 3806, hosts | [CohenTables](src/CohenTables.lean) uses the published `BoundedGroup`, `normalGroupIso`, `quotientCodeRange_card` and `quotientCodeRepresentative_isom` on the full set of codes. [CohenUpper](src/CohenUpper.lean) applies `padHosts` with a direct factor of size K. |
| 3808–3815 | [CohenSmall](src/CohenSmall.lean) proves the general δ⁺ case using the published `GroupUniversality` singleton history, elementary model and permutation constructions. Specializing δ = ℵ₀ and padding gives one host. The trivial group rules out zero hosts even for the restricted class. |

## Remaining model dependency

The ambient Lean types represent sets **in the extension**. The pin includes
`IU1637Cohen.AddPoset`, its finite-condition order at ℵ₀, and
`EastonGround.PosetRO`. It supplies no complete producer of §16.4.10.
The local structures `GroundTrace`, `GenericExtension` and `CohenExtension`
state the fragment required of that producer. They distinguish ground
subsets and cardinalities, encode ground GCH and preservation, specify a
generic filter meeting old dense sets, and require the truth lemma for
subsets of old sets using ground Boolean names. They identify the old K
carrier, K = ℵ_{ω₁} and K = 2^ℵ₀ as in §16.4.10. No bound on new power
sets at the large cardinals or on host numbers is an input. The structures
do not axiomatize all of ZFC or themselves establish the existence of
a forcing extension. The unresolved step is to instantiate these data
from the actual §16.4.10 construction.


**Numbered coverage:** Both group host numbers and their attainment are checked given the exact `CohenSpectrum.CohenExtension K` data. The actual §16.4.10 extension interpreting those names and the relative consistency transfer are not supplied.

## Original verification

[Exact public source selector](public-selectors.tsv) identifies the 209 unchanged public dependencies by their original paths and Git blobs. Their files are not duplicated here. The [source-bound original kernel receipts](receipts/verification-public.log) record the checked scope under stock pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The results use only the standard Lean axiom trio; this does not discharge any stated mathematical hypotheses. The public verification transcript redacts local build paths only. Original transcript SHA-256: `098398ed1539e1dfdb379f802c631c8df9162920c730381b609a5858ac97dece`.
