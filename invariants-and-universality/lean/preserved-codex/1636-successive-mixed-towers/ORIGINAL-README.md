# §16.3.6 · Relative density and mixed integral tensors

This source delta proves part of the [simultaneous continuum model](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3389-L3410). The checked endpoint is [IU.Model1636.Mixed.successive_mixed](src/IU1636Mixed.lean#L62). The sole hypothesis is the published GroundGCH. The proof retains one locked graph, one ladder system, one table F, one roster e, and one W on the original PosetRO (Pair F e).

**The full printed theorem remains open.** The ordinal towers below give a precise reduction of the mixed single-host problem. No claim of a universal standard Borel presentation for the unrestricted mixed case is made.

## Forcing and sizes

* The imported Steps.successive runs the published locked-block result at ν = ℵ₁, Λ = ℵ₂ and θ = ℵ₃. Steps.table uses graph_to_named_table, countable_palette and successor_color_square. Intermediate includes the countable-power calculation, CH, the two powers, guessing and the named table. Steps.continue_graph uses the actual relative iteration, including local reading, Fσ realization, relabeling, both powers and the same ladders. The imported ModelData includes countable streams after the real extension. The proof reaches this data through Hosts.Ternary.successive_ternary and its retained projections.
* [RelativeBasis](src/RelativeBasis1636.lean) and [RelativeDensity](src/RelativeDensity1636.lean) prove density exactly Λ in the quotient. An arbitrary final Boolean open can serve as an entry of the list. Density allows any first-stage restriction of that entry and is tested below every nonzero first-stage event. Record codes yield the upper bound. A common initial bound on the labels in short witnesses for a smaller list leaves a free bit. Forcing the opposite bit in a witness contradicts density.
* [RelativeChain](src/RelativeChain1636.lean) uses the checked local countable reduction to exclude an uncountable antichain in the quotient on any nonzero base event. This concerns the second forcing over the first. The full iteration has the separate successor chain bound. The same file proves that every fixed generic label differs from every ground real and excludes a two-valued evaluation preserving complements and countable meets.
* [NamePower](src/NamePower1636.lean) proves θ^Λ = θ for names before and after adjoining the reals. A θ-indexed list is surjective on all Λ-arrays of θ-names. Any shorter list misses an array on every positive piece. Nonzero pieces have support of size at most Λ by the chain bound. The original preservation assertion and regular-cardinal protection are both exposed by Calculation.
* [RawSize](src/RawSize1636.lean) proves that the ground cardinalities of the final Boolean algebra and of its Λ-valued names are both θ. The forced power at ν excludes a smaller algebra by ground GCH. The proof injects the Boolean algebra into the ordinal names. Thus the cardinal hypotheses of IU1645.internalTensor fail in addition to its guest-size restriction.

## Mixed hosts

A guest uses exactly IU1645.TensorName on the checked ordinal Λ. Laws and embeddings quantify over all smaller Boolean pieces. There is no exponent restriction. The construction handles every finite nonempty arity and separately the group laws of IU1645.Law.

1. [MixedSections](src/MixedSections1636.lean), [MixedFamily](src/MixedFamily1636.lean) and [MixedLocal](src/MixedLocal1636.lean) put any specified family of at most Λ local guests into one internal host. The local conditions can differ across guests. Each embedding works on its original condition. The proof uses the public padding and stalk maps and closes the sections of all sorts together under the group operations and tensor. The common host satisfies its laws at the top event. These proofs need only the indicated generating sections. They use neither a bounded-exponent decomposition nor an assumption that all diagrams admit one palette.
2. [MixedCodes](src/MixedCodes1636.lean) retains the carrier on checked points, the unit and multiplication table of each group, and the tensor table on checked tuples. Agreement of these data on global lawful names yields an embedding on arbitrary typed names. The ground number of possible codes is at most θ. Unconstrained functions outside the indicated domains do not enter the count.
3. [MixedTower](src/MixedTower1636.lean) and [MixedCofinal](src/MixedCofinal1636.lean) construct a θ-indexed chain under embeddability. Every previous stage and every previous item on the covering list embed into each new stage. Every specified family of at most Λ local guests embeds on its original conditions into every sufficiently late stage. Transition maps need not commute.
4. [MixedAbsorb](src/MixedAbsorb1636.lean) and [MixedMinimum](src/MixedMinimum1636.lean) show that a cover shorter than θ on a nonzero condition makes every sufficiently late stage a universal host there. The original Problem.value on each nonzero condition is either 1 or θ, and the corresponding cover is attained. The proof does not select the first alternative. The unrestricted group upper bound also holds for the named arbitrary ambient group problem.
5. [MixedRows](src/MixedRows1636.lean) keeps the published semigroup and bounded-tensor results unchanged. One real operation per positive finite arity factors the operations of every stage of the corresponding chain, with W-name Borel bit tests. The factor maps alone need not be homomorphisms. The Borel assertion here concerns those tests and the previously verified charts.

## First remaining obligations

For the unrestricted binary case take A = PosetRO (Pair F e). It remains to prove that the actual chain for tensors A (Fin 2) lam lam admits a cover at top of length strictly below theta.ord. Mixed.Absorbs.tail_of_short would then give a single named host with laws at top and dense embeddings for every locally typed guest. The argument for families of size at most Λ permits the host to depend on that family. It gives no common cutoff for all θ many codes.

The ordinary host specialization Steps.ordinary_hosts requires ModelData Prop. Calculation.model lives on the nontrivial product algebra. The ground continuum is ℵ₁ and Steps.ground_mismatch proves that the ordinary Coexistence statement is false in that ground. An interpretation in the actual extension remains necessary. This delta supplies no transfer to ordinary external classes, no proof of the full positive and negative variety assertions there, no full Borel tensor and group presentations, no countable multilinear cycle interpretation, and no independent relative-consistency conclusion.

## Source selectors and verification

The original print has Git blob `3405598aa5649ec089a6998847d2ebdaf4b58f4c` and SHA-256 `3118fea61b1a720120e929f19cc34d9c648efa93a2412ccbaee0079eb77fda4f`. All public sources are from shalunov/math. The three synchronized tables [imports](imports.tsv), [revisions](revisions.tsv) and [bindings](bindings.tsv) fix public repository paths, revisions, Git blobs, exact source digests and object bindings.

| Input group | Commit | Modules |
|---|---|---:|
| Original forcing and dependencies, including the inherited receiver audit | 8d34d2becf0b68072f8eb133f99b943511be3470 | 551 |
| Internal hosts and binary bounded tensor | 96bf4fb66e475191591f1e49dc3e75e42d60847f | 38 |
| Ternary bounded tensor | 4d3418afcdedde0bde5ea40c396ef0a2caff0896 | 20 |
| Additional public dependencies of Hosts1645 | 8d34d2becf0b68072f8eb133f99b943511be3470 | 51 |

[order.txt](order.txt) lists all 15 new proof modules. [sources.tsv](sources.tsv) also fixes the separate audit and [direct-imports.tsv](direct-imports.tsv) records new edges. Lean 4.35.0 is pinned at eb6cafb7290e8bd5f2937522d8d804f58f02bafc and Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679. Stock metadata is included. Public object trees matching the manifest and pinned Mathlib dependencies are required. The isolated verification copies only the bound public modules. Repeated --objects paths are accepted.

```sh
sha256sum -c SHA256SUMS
python3 verify.py /path/to/8d34d2b --recent /path/to/96bf4fb --ternary /path/to/4d3418a --objects /path/to/checked-public-objects --stock-path "$STOCK_LEAN_PATH"
```

[verification.tsv](verification.tsv) and [checks.json](receipts/checks.json) give the source and object digests, strict exits and separate named kernel checks for each new module. The [audit log](receipts/AuditMixed1636.log) records nominal types, definitions and endpoint axioms. The [axiom table](receipts/axioms.tsv) reports the Lean.collectAxioms check of all 161 declarations in the 15 proof modules. Only propext, Classical.choice and Quot.sound are permitted. No previous archives or compiled objects are included.
