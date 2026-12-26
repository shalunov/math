# §16.3.8 · Cohen spectrum

Import `Cohen1638`. The numbered theorem is **`IU1638.cohen`**.
The direct numerical statement is **`IU1638.cohen_top`**.
The equivalent assertion for W-name sets of host graphs is **`IU1638.cohen_families`**.

For ground cardinals ℵ₀ < λ ≤ κ ≤ θ with κ^ℵ₀ = κ, every finite r ≥ 2 satisfies

    uᵣ(λ,κ) = Uᵣ,κ(λ,κ) = max(U₂,κᵛ(λ,κ), Cᵛ(θ,κ,λ))

in the regular-open completion of Add(ω,θ). The equalities hold on every positive Boolean condition. Both statements of least length have truth value top. There is no remaining parameter for an omitted-coordinate proof, a list of hosts, a cardinal preservation assertion or a generic filter.

## Reading the formal statement

- `PosetRO (AddPoset ℵ₀ θ)` is the completion of the actual order of finite partial assignments on θ × ω, with larger graphs stronger. The proof uses the public change of columns `addIso` to work internally with θ × ω₁ repeated words. `standard` and `supported_back` transport the original values and supports under this identification.
- `IU.Root.Packing.ArrayNumber 2 lam κ (Slot κ)` is the ground binary-input, κ-output universality number. `Slot c` is the ordinal carrier of the initial ordinal of c. `IU1637.cover θ κ lam` is the ground minimum with host bound κ and test bound λ.
- `WU p r lam κ d` is the least cardinal budget for a W-name list covering every locally typed d-valued target on λʳ by host tables on κʳ. The output palette d is 2 or κ. `Wwitness` tests each whole tuple after a single choice of index and label graph. `WleastTruth` includes noncollapse, attainment and exclusion of every shorter ordinal name. `cohen_families` uses the actual set-size predicate `IU1632.Raw.smallValue`, with both directions proved in `Family1638`.
- The intermediate partition semantics in `API1638` is related to these W-names by `budget_iff_WBudget`, `budget_iff_WlistTruth` and `family_iff_Budget`. The early, more local row-support interface `IU1638.Omission` remains available for compatibility. The final proof takes the independent `IU1637.AddLower` at the original carrier and supplies it using `IU1637.omitted_coordinate_and_add`.

## Proof guide

1. `Supports1638` embeds supported ordinal partitions into the completion of the retained order. It applies `IU1631.exactTransfer` to that order. Its partition count bounds all required names. `Upper1638` uses `support_of_cc` at λ for the target and applies the ground arity theorem `arity_reduce_largest`. The index of a cover member and the index of a ground table fit the maximum budget, also when it is one.
2. `Reduction1638` packs the finite tuple of label names on the same Boolean piece and reduces both palettes to binary squares. `Native1638` proves the actual translation to the producer's table and label predicates. It obtains the original fixed supports from `IU1637.add_fixed_ground_cover`, their projected cover and the lower bound from §16.3.7.
3. `Square1638` embeds an arbitrary request on two sets of size at most λ. In `Decoder1638` the column axis is λ × ω. The bits are those of κ distinguished Cohen columns. `Permutation1638` and `MoveReads1638` reserve coordinates per host, then move the decided condition and both label families with a single permutation fixing that host and all distinguished columns. The case θ = κ takes the entire coordinate set.
4. The row and column codes in `Hit` must decode to the same retained condition. `Trace.compare` tests both outputs on the same labelled tuple. `word_eq_of_bits` gives uniqueness by a fresh bit. A single ground decoder works per host, with zero on a miss. The original list index set is unchanged.
5. `Spectrum1638` combines these arguments and proves budget equivalence on every positive piece. `Cohen1638` supplies the original donor and exposes the endpoints. The Lean consumer in `Audit1638.lean` checks the numerical statement and inspects proof-term dependencies.

## Original check and source selection

[Exact ordered selector](source-selectors.tsv) chooses the 67 original source owners by immutable Git and SHA identifiers. It uses the published exact §16.3.1 transfer and §16.3.7 Boolean-valued omission packages without copying them. In particular the Cohen application uses the checked `IU1637.AddLower` arm, not a general arbitrary-name premise. The separate [`cohen_families`](source/Cohen1638.lean#L40-L54) proves the family-set assertion for actual W-names using the original size predicate.

[Original compile and kernel exits](receipts/checks.tsv), [replay transcript](receipts/replay-public.log), [fresh closure replay](receipts/fresh.log), [audit source](Audit1638.lean), and [axiom output](receipts/audit.log) preserve the stock Lean 4.35.0 check, with exact Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and only the standard axiom trio. The replay transcript redacts one local build path; its original SHA-256 is `d9a82074d1e71dcd0d7e62424512e01793ad814064ae43e549474821d17dc58d`. The theorem is in the book's regular-open Boolean-valued W-name semantics. It makes no claim to have constructed an external transitive generic extension.
