# Transport proof and statement crosswalk

[The printed proof, lines 549–550](https://github.com/shalunov/math/blob/c3fe73de6e75d6969a735536f65404cdfa5ae9a3/invariants-and-universality/Source/bridge.tex#L549-L550) asks for pullback by a reduction for any other presentation. All reductions use the public `Chapter1.Reduces`, namely a measurable map preserving and reflecting the given relations. A bireduction here means one reduction in each direction. Neither map is required to invert the other.

## Original experiments

[Module 1](src/IUPrintedSharpCommonLaw742OriginalExperimentPullback.lean) takes a reduction r from D to P. Given an experiment on P, it builds an actual [PrintedUniformExperiment](https://github.com/shalunov/math/blob/c3fe73de6e75d6969a735536f65404cdfa5ae9a3/invariants-and-universality/lean/verified/followup/PrintedJointOptimalLaws.lean#L733-L763) on D. There is no prior assumption of a solution or of a copy inside a control fibre.

| Public constructor | Pullback and retained data |
|---|---|
| `first` | The reward at d is the original reward at r(d). Both output spaces, the positive norm-closed ideal, prescribed first marginal and feasible witness remain unchanged. |
| `two` | Both prescribed marginals remain unchanged. The section identity at r(d) transfers the repair-depth hypothesis pointwise. |
| `haar` | The event on a single tape is pulled back in its parameter. The original Haar constructor still evaluates the same difference of two tapes with the same fair marginals. |

The public pullback lemmas supply joint measurability and invariance. `readOriginalLaw` reduces to the identity equivalence on measures in each case. The next three theorems verify membership in the same feasible family, equality of rewards for every law, and equality of the full feasible suprema. `originalClassControl` unfolds precisely one index and target point of [FibreControls](https://github.com/shalunov/math/blob/c3fe73de6e75d6969a735536f65404cdfa5ae9a3/invariants-and-universality/lean/verified/followup/PrintedJointOptimalLaws.lean#L412-L419). The proof reuses the given finite measure T for that class, along with nonemptiness and the equality of controlled and unrestricted suprema.

## Two presentation changes

[Module 2](src/IUPrintedSharpCommonLaw742PresentationTransport.lean) proves both one-way implications and both equivalences. If D admits the universal conclusion with L, a source reduction r from D to P and a copy reduction s from K to L give the conclusion on P with K. The entire family is solved once after precomposition with r. For the returned reducing copy t from L to D, `readOriginalJointOptimum` uses the single map r ∘ t ∘ s from K to P, independent of the experiment index. The law at each index is the same returned law throughout the copy.

* `allOriginalSystemsHaveJointOptimum_iff_of_bireductions` handles the dependent family of separate observations.
* `allOriginalSystemsHaveOneSharedOptimum_iff_of_bireductions` handles one shared observation. The equality `pullOriginalObservation_repeatOneControl` holds by reflexivity. It ensures that the observation is pulled back once and repeated literally.

Both implications use actual reductions in opposite directions for source and copy. The reverse implication swaps both pairs. The transport lemmas do not require Borel graphs of analytic targets and do not add countability or space assumptions.

## Printed endpoints

[Module 3](src/IUPrintedSharpCommonLaw742ArbitraryPresentations.lean) uses the two reductions already in `M.initial a` to connect the actual top prefix to the FS model of Jₐ. Composing with the supplied presentation reductions gives the two source maps. The copy is any relation bireducible with the FS model of Jᵦ. The new endpoints quantify over arbitrary source and copy carriers in independent universes. The only presentation hypotheses are the two pairs of measurable reductions.

[Lines 526–537](https://github.com/shalunov/math/blob/c3fe73de6e75d6969a735536f65404cdfa5ae9a3/invariants-and-universality/Source/bridge.tex#L526-L537) retain 0 < b ≤ a, countability of the ordinals below a, the original instantiated printed ladder, a nonempty countable experiment index type, and nonempty standard Borel targets with analytic equivalence graphs. The separate case gives both the iff with exclusion of J at the critical threshold from the product and the failure iff with cuts bounded by the threshold, supremum exactly the threshold and the indicated component reductions. The shared case uses exactly one analytic target. Both endpoint proofs rewrite the corresponding universal assertion and invoke the frozen theorem. No transport premise, optimization oracle or additional restriction on the cuts is assumed.
