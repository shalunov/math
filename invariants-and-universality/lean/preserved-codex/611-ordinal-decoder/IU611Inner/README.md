# §6.1.1 — The inner model, codes and quotient kernel

This is a source delta for the proof of [A sharp bound for hereditarily countable objects](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Choice-on-Quotients.tex#L15-L95), Git blob `63ec319ed6295e03f9e68cec7e45691162bf90e3`.

**The numbered theorem remains open.** The new result is [IU611.L.sharpHC](src/IU611SharpHC.lean#L78). Given the original internal AD⁺ and Cantor space in an arbitrary membership model of ZF, it constructs the actual subtype of objects in the hierarchy based at the transitive closure of {P(C)}. It proves ZF and all four AD⁺ clauses there. It recovers each arbitrary family S of HC objects, descends the no-injection premise, and provides an actual surjection and kernel for nonempty S. It rules out the E₀-reduction alternative. There is no assumption about the definability of S. The named printed conclusion is not declared.

## Dependencies and reproducibility

The 47 modules under `src` comprise 46 new mathematical modules and the importing audit. Use stock Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` with its matching leanchecker. These modules use the Prelude and the existing IU611 stack. There is no Mathlib import. The project pin remains `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The existing base is `IU611-Internal-Coding-Obstruction-Sharpness-16b98044.zip`, SHA-256 `a7911f45e3e9a189e655d776d36a377380d154b61e97662be8e9d2bde11066be`. Its input manifest hash is `16b9804482fd71033a9f135e19e23455aec340aa91cfdc541eb866f4e7ece66c`. Its original source and object binding table is reproduced byte for byte as [Dependency.tsv](Dependency.tsv), SHA-256 `1134397a8d3bf1f7b6a236efe4814c307ade35df1d6171095e12f3a197cd2947`. The [neutral membership language](https://github.com/shalunov/math/blob/20c85d4946d403a572a096174cfb6f3b859b6839/invariants-and-universality/lean/preserved-codex/16410-scoped/CohenModel.lean#L13-L110) is Git blob `cb3a1ef6538eeb0a4e4013d41cacaff9e6c59fd9`. The direct base import is `IU611Scope`. No old source or object is replaced, included a second time, or rebuilt by this verifier.

With the base sources and corresponding verified objects available, run the following in this directory. The third argument is a new directory name for the replay receipts.

```sh
sha256sum -c Manifest.sha256
./verify.sh /path/to/base-objects /path/to/base-src recheck
```

The verifier checks all 33 prior source and object hashes, the neutral Git blob, the new inputs, toolchain, compiler, named kernel replays and audit. [Modules.txt](Modules.txt) gives import order. [Inputs.sha256](Inputs.sha256) hashes the precise source inputs, verifier and dependency record. [original/run.log](original/run.log), [original/bindings.tsv](original/bindings.tsv), each module's compiler and kernel logs, and the [audit stream](original/IU611InnerAudit.compiler.log) are the actual verification results. Empty compiler logs mean the strict compiler emitted no text. The audit contains 380 explicit declaration checks with only propext, Classical.choice and Quot.sound allowed. Classical choice in the metatheory does not install Choice in either model. The constants for K and omegaTwo are unused in the interpreted ZF and AD⁺ language.

## Printed clauses and checked declarations

| Printed work | Source |
| --- | --- |
| Internal interpretation and construction in lines 48–51 | [Hierarchy](src/IU611Hierarchy.lean), [truth tables](src/IU611Truth.lean), [formula realization](src/IU611Satisfaction.lean), [truth uniqueness](src/IU611TruthUnique.lean) |
| Ordinal recursion, reflection, Separation and Replacement | [Recur](src/IU611Recur.lean), [Reflection](src/IU611Reflection.lean), [Schemas](src/IU611Schemas.lean), [Submodel](src/IU611Submodel.lean), [modelZF](src/IU611InnerZF.lean#L29) |
| All reals and sets of reals, same Θ, relations on real images | [canonical](src/IU611Shared.lean#L23), [Shared.theta](src/IU611Theta.lean#L55), [image products](src/IU611ImageProducts.lean) |
| AD, DC on reals, λ histories, plays, readout and actual strategies | [Descent](src/IU611Descent.lean), [Words](src/IU611Words.lean), [Turns](src/IU611Turns.lean), [Winning](src/IU611Winning.lean), [Shared.ordinal](src/IU611OrdinalDescent.lean#L19) |
| Infinity-Borel locality for this inclusion and absolute evaluation | [prune](src/IU611Prune.lean#L27), [alphabet collapse](src/IU611Alphabet.lean), [localCode and Shared.positive](src/IU611LocalCode.lean#L69), [BorelDown](src/IU611BorelDown.lean) |
| Internal collapse and the same HC, arbitrary subsets and relations | [foldExists](src/IU611Collapse.lean#L18), [Isomorphism](src/IU611Isomorphism.lean), [BinaryCodes](src/IU611BinaryCodes.lean), [Transport](src/IU611Transport.lean), [Shared.sharpHC](src/IU611SharpHC.lean#L50) |
| Surjection onto nonempty S, actual kernel and E₀ obstruction | [printedSurjection](src/IU611RealImages.lean#L95), [Kernel](src/IU611Kernel.lean), [Shared.problem](src/IU611SharpHC.lean#L58) |
| Well-ordered separating family to an injection into P(δ) | [Kernel.pattern](src/IU611Kernel.lean#L66) proves this conversion. It does not provide the family. |
| (2) ⇒ (3), (3) ⇒ (1), W attainment, and ascent of the orders | Unchanged base declarations IU611.qhc_verified, IU611.noInjectionPower, IU611.Inclusion.assignmentUp, checked at the new boundary in [InnerAudit](src/IU611InnerAudit.lean). |

### Local code argument

The proof uses the pruning idea in [Larson’s account of Woodin's argument](https://paulblarson.github.io/Tutorial_AD_plus.pdf#page=13). For a union node keep a child whenever it is the least true child for some real. Keep the unique child of every retained complement. A sequence of Cantor parameters fixes at most one reachable node of each length. The actual retained tree and the set of all alphabet symbols it uses are thus surjective images of subsets of C. Collapse that alphabet to its ordinal order type, transport the tree and all evaluations, and use the common power set of C. This proves precisely the required descent to the canonical inclusion. The stronger assertion of locality in L(A,ℝ) for arbitrary A is outside this argument.

### Remaining mathematical obligations

For the actual kernel produced by `Shared.problem`, construct the separating family from the nonreduction via Hjorth's theorem in [Chan–Jackson, Fact 5.3](https://williamchan-math.github.io/papers/disjoint_union_smooth.pdf#page=11). Then supply the ordinal-definition results corresponding to Facts 2.3–2.4 and 3.3, including the internal natural-model argument that they require. The constructed hierarchy has its stage equations and satisfies ZF. No separate internal idempotence theorem for that hierarchy is asserted. Construct the uniform least-definition orders with the pair of tagged ordinal parameters, use assignmentUp and close the printed equivalences. No conclusion from these missing steps is assumed in sharpHC. The base uses a direct determinacy obstruction for the no-injection implication. There is no new general ordered-readout or meager-union theorem here.
