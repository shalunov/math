# §11.12.2 · Thinning a supplied ground agreement set

This result joins the symbol projections to coordinate thinning in the ground-model step of geo:l:random, Geometry-of-Measure-Extensions.tex line 1382. The manuscript revision is 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, Git blob da972ca469bce352e9ab5ee6363e88fdb1e833f6.

## Scope

IU11122.ground_symbol_thinning in src/IU11122GroundSymbolThinning.lean line 42 uses one IU16410.ZFCModel, one SymbolChart with actual code graph K and original roster family N, its PairReader and the source probability μ on (X,b). The supplied g is measurable into the signed carrier S with its chart Borel algebra β. The assumptions include E ⊆ X, g(x) = K(x) on E, a universally null subset Z of S, and membership of each original N(x)(n) in Z for x in X and n in the model's omega. The last condition refers directly to the actual rows, so it also covers any padded symbols. Neither E nor K has to be measurable.

The theorem produces the composed family F, a measurable μ-null patch H, the internal difference E′ = E ∖ H and a single internally countable measurable C ⊆ Z. All original N(x)(n) lie in C on E′. If E has no measurable μ-null superset, E′ also has none. This is the same-probability statement for sets in the ground model. The proof assumes the agreement witness. It makes no claim of agreement existence, Lebesgue equivalence, transfer of outer mass across models, generic lookup, or the whole numbered lemma.

## Checked proof

1. IU11122SymbolComposition lines 15–70. Two consecutive preimages establish measurability. The ComposedSymbol formula reads P(n), g(x), P(n)(g(x)) and F(n)(x) through actual graph entries. compose_internal gives each composition. A bounded relation into the map space X → S and select over the model's omega produce the simultaneous roster.
2. IU11122AgreedSymbols lines 15–44. The original symbol_chart_projections theorem supplies P with the actual signed-zero default and its full readback on K. AgreedSymbols retains these witnesses, the composition law on X, and equality with the original N rows on E.
3. IU11122GroundSymbolThinning lines 14–67. The unchanged coordinate_thinning theorem is applied to F with the same μ and β. Agreement then gives the original symbols on the difference. The auxiliary lift_ground_hull uses prefix_event_pair and null_patch_step to unite a proposed measurable null hull of E′ with H, obtaining a measurable null hull of E. NoNullHull states only the absence of such an internal superset.

## Verification and inputs

The two direct imports are IU11122SymbolProjections, Git blob 5269e1c1ecc8b5a06363366ac8841cf09a67544a at shalunov/math 96f40bf0474f9db341a576d6939d36a461b0c2d8, and IU11122CoordinateThinning, Git blob be073fd9fa120a12b5fa0e9c860fbf1bf3e0a389 at 1f3b5922a98ff4b552102639df169d521d3bae38. The original projection manifest SHA-256 is 7c1fc649e911debdf8ab90c0ab92f411eb6161c8cf62c7a8e01f0c80494f7f77. The original thinning manifest SHA-256 is 0c730bf6284204aa24585b00e884cd45ffdddbd6f95bccac98377955c141cb33.

receipt/inputs.tsv lists all 321 frozen providers with public paths, pinned revisions, source and object identities, direct imports and reachability. receipt/order.txt contains the 312 reachable predecessors in their original relative order followed by three new modules. receipt/new.tsv binds the new files and their checked objects. Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 are pinned. Only the new modules were compiled with trust zero, kernel type checking, fatal warnings and both implicit options disabled. Each has a separate named leanchecker replay. The heads, endpoint and axiom checks bind their inputs and final object. All 16 declarations including seven theorems and the five AgreedSymbols fields were audited. Only propext, Classical.choice and Quot.sound occur.

The portable package includes the original receipt/manifest.tsv, source and verification scripts, raw receipts and audit inputs. INDEX/members.tsv lists the portable originals. Compiled objects, unchanged public sources and stock caches are omitted with original identities preserved.
