# Original statement and proof crosswalk

The numbering below is from the pinned [Least-Supports.tex](https://github.com/shalunov/math/blob/c3fe73de6e75d6969a735536f65404cdfa5ae9a3/invariants-and-universality/Source/Least-Supports.tex#L890-L943), L890–943. All new declarations belong to `InvariantsUniversality.ThirdPower`. The stock dependencies retain their public namespaces.

| Original lines | Lean source | What is checked |
| --- | --- | --- |
| 890–892, 896–897 | [PowerDefs 13–35](src/PowerDefs.lean#L13), [63 onward](src/PowerDefs.lean#L63) | `Hom`, `Red`, `Perp` and `perp_iff_range` implement directed primeness, including a single actual Borel reduction and a literal class containing the image of its range. |
| 899–909 | [PowerDefs 13–35, 51–60](src/PowerDefs.lean#L13), [PowerMain 87 onward](src/PowerMain.lean#L87) | `power E` is E on every coordinate. Its equivalence and Borel graph are derived. `Embeds` quantifies over **every** Borel set in the residual filter. `SigmaThree` permits the Gδ family to depend on the target point. The Polish target universe is arbitrary. |
| 912–914 | [PowerCodes 14–36](src/PowerCodes.lean#L14), [PowerMain 72–83](src/PowerMain.lean#L72) | Open approximants to the preimages of countably many basis opens give continuity on a comeager Borel set. The first use of `emb` here supplies a continuous reduction a into it. Composition gives a continuous homomorphism. |
| 914–919 | [PowerDefs 31–49](src/PowerDefs.lean#L31), [PowerPoint 142 onward](src/PowerPoint.lean#L142) | For every t there is k with the displayed relation eventually in the residual filter on the dependent product over **all** i ≥ k of the actual closed subtypes. `paste` keeps t below k and reads the tail starting at k. |
| 920–921 | [PowerPoint 81–113](src/PowerPoint.lean#L81) | `representatives` takes a countable dense subset inside each class and shows its closure contains the class closure. `select_section` uses those very subtypes with the discrete topology. Their maps into the closed subtypes have dense range. |
| 921–923 | [PowerPoint 119–125](src/PowerPoint.lean#L119), [13–31](src/PowerPoint.lean#L13) | `class_preimage` gives equality of the full preimage with a countable union of Gδ pieces. Homomorphism covers every product representative. `cylinder` applies Baire to closures of the pulled-back pieces and bounds a finite support to obtain an exact prefix. |
| 924–925 | [PowerPoint 33–78](src/PowerPoint.lean#L33) | For each nonempty open in the closed tail, `DenseRange.piMap` supplies a representative tail. Extend it by the chosen prefix. The preimage of the open under the continuous tail projection, intersected with that exact open cylinder, meets the chosen piece. Its section is dense and Gδ by continuous pasting, hence residual. |
| 925–926 | [PowerPoint 130–158](src/PowerPoint.lean#L130) | `restore` invokes the homomorphism between the two pasted inputs. It uses class membership only below k and reflexivity for their common tail. No boundary point of a closure is assumed equivalent to the original coordinate. The restored statement is for the full class. |
| 928–931 | [PowerCodes 42–112](src/PowerCodes.lean#L42) | `hitCode` encodes basis hits at all coordinates by pairing naturals. Each hit is a projection of a Borel set. Public `analytic_baire` gives the Baire property. The code is invariant and determines all closures. Compactness and countability of classes are unnecessary. Restrict to one comeager Borel continuity set via `emb` and apply primeness to Δ. The composite r fixes all closures simultaneously. |
| 932–935 | [PowerMain 14–36, 48–61](src/PowerMain.lean#L14), [PowerTest 10–34](src/PowerTest.lean#L10) | `blocks r` puts r(xʲ)ᵢ into slot pair(j,i), measurably and with reflection. The closure tuple of a single reference array works for every array. `measurable_test` applies public `measurableSet_largeParameters` to the complement in the product with the fixed Polish tail. Pointwise success proves the Borel tests cover. |
| 935–939 | [PowerFreeze 15–82](src/PowerFreeze.lean#L15) | Choose a nonmeager test and an open representative modulo meager sets. Freeze the union of its finite cylinder support and the blocks read before k. Pull back by the homeomorphism splitting off those blocks. Public `TauCeti.eventually_eventually_left_of_mem_residual` gives a good section meeting the prescribed neighborhood. |
| 939–942 | [PowerTest 37–55](src/PowerTest.lean#L37), [PowerMain 62–83](src/PowerMain.lean#L62) | The remaining pairs of indices are bijective with ℕ. The map g filling those slots is continuous and reflects every E comparison. A final continuous reduction b lands in the comeager Borel successful preimage. Equal prefixes allow one common tail from two residual sets in a nonempty Polish product. |
| 904–907, 912 | [PowerMain 87–109](src/PowerMain.lean#L87) | The reverse implication uses equality on a universe lift of Cantor space. Its graph is Borel and each singleton is Gδ. Composing with lift and projecting equality back gives precisely Δ on ℕ → Bool. |

## One copy

For an original Borel homomorphism F, the continuous map used in the pointwise theorem is F ∘ a. The final witness for F, using the names above, is

```text
x ↦ a (blocks r (g (b x)))
```

Both its domain and codomain are ℕ → X with P = E^ω. The intermediate block space disappears by the explicit bijection in `freeze`. The three calls to the printed embedding hypothesis concern the continuity set of F, the continuity set of the invariant code, and the successful Borel section, respectively. Each call uses the original P.
