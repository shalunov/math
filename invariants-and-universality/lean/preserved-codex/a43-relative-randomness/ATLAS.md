# A.4.3 | Statement and dependency atlas

## What is proved

`RR/EditionXII.lean` imports the two completed proof branches. Its three declarations have these types.

```lean
RR.editionXII_A43.{u} :
  RR.Internal.ADTheorem.{u} ∧ RR.BorelDegreeTheorem
RR.editionXII_graph.{u} :
  RR.Internal.GraphTheorem.{u} ∧ RR.BorelDegreeTheorem
RR.editionXII_with_Sacks.{u} :
  RR.Internal.ADTheorem.{u} ∧ RR.BorelDegreeTheorem ∧ RR.WalshNegative
```

The statement of record is [Edition XII, §A.4.3](https://github.com/shalunov/math/blob/8d89de68c1fe265efa4cdac4fe6dbd0b088c3adc/invariants-and-universality/Source/edition-xii-relative-randomness.tex#L12-L34). The theorem build reads Lean sources.

### Independent statement comparison

| Printed clause | Internal interpretation | Borel interpretation |
|---|---|---|
| Lines 13–14, ambient mathematics | `IU823FO.Model.{u}` with `AD M` and `DC M`, for every universe level and every such model | Ordinary Lean and Mathlib with the Chapter 8 real and degree definitions |
| Arbitrary degree map or map with a Borel lift | `MapsDegrees M H` for an object H, equivalently `DegreeMap F` for its value on representatives | `H : ActualDegrees → ActualDegrees` with a measurable tape map f satisfying H([x]) = [f(x)] |
| Lines 14–15, 20, strictly raising on a cone | ∃ b, ∀ x ≥ b, ∃ y with F(x) = [y], x ≤ₜ y and y ≰ₜ x | `Cone (At H Strict)` with both comparisons given by `ActualTuringLe` |
| Lines 15–16, 22–26, computes a relative random | ∃ c, ∀ x ≥ c, ∃ y,r with F(x) = [y], r ≤ₜ y and `MartinLof x r` | `Cone (At H RandomBelow)` with `ActualTuringLe r y` and `MartinLofRelative x r` |
| Lines 16–17, 27–28, c.e. degree | ∃ d, ∀ x ≥ d, ∃ y and e in the model with F(x) = [y] and y(i) = 1 iff `Halts x (cp e i)` | ∃ d, ∀ x ≥ d, ∃ e with [Wₑˣ] = H([x]) |
| Lines 17, 20–21, jump | ∃ h, ∀ x ≥ h, F(x) = `degree (jump x)` | ∃ h, ∀ x ≥ h, H([x]) = `actualDegree (jumpTape x)` |
| Lines 29–34, Sacks | Consequence of the ordinary branch | No single e gives an invariant map with x <ₜ Wₑˣ <ₜ x′ for every x |

The existential bases in these clauses are separate. The random real has its own existential quantifier and may have strictly lower degree than the output. No reduction index for equivalent inputs is part of either invariance definition. The c.e. index follows the input on the cone. The Sacks question instead fixes its single index before all inputs.

* `InternalCheck.lean:8–36` states the degree-graph assertion with the pair-membership, oracle and cone quantifiers spelled out. It also checks the expanded representative version against each of the two proofs. `PrintedCheck.lean:14–39` expands the Borel assertion and the single-index assertion. `Endpoint.lean` independently expands the lift, quotient and fixed-index statements. These clients import compiled results. They supply no additional assumptions to the proofs.
* `stock/IU823Sem.lean:11–25` lists the ZF axioms including separation and replacement over membership formulas. Internal naturals and reals are objects in this model. Lines 85–110 give the oracle order, degree, game determinacy and graph convention. See `stock/IU8111DC.lean:22` for dependent choice, `stock/YuRecurrence.lean:19–25` for tests, and `stock/YuJump.lean:46–47` for the halting real. The statement is a semantic theorem over arbitrary models. It asserts neither the existence of such a model nor ambient determinacy in Lean. No standardness, transitivity, or external countability of a model is assumed.
* In `RR/ModelDegreeGraph.lean`, each row H([x],−) contains exactly one object, itself a degree. Values at nondegrees are immaterial. Replacement on the power set of omega constructs the graph of the pullback. In the other direction replacement sends x to the ordered pair ([x],F(x)). Invariance makes the resulting graph functional. `degree_graph_iff` and `graph_iff` prove these conversions. The witnesses that each output is a degree are pointwise. No global representative map is required.
* In `RR/Interfaces.lean`, `lift_exists` uses the quotient eliminator and ordinary invariance. `Lift.invariant` uses the converse. `quotient_iff` verifies that strict increase, random computation and the c.e. degree condition all transfer to the particular lift. The conclusion uses equality in the actual degree quotient.

### Historical question

[James Walsh, “On the Hierarchy of Natural Theories”, §6, Definitions 6.1–6.2 and Question 6.3](https://doi.org/10.1017/bsl.2025.10137) asks for an operator W on reals. The first definition fixes one index e and then requires W(A) = Wₑᴬ for every A. The second takes Turing equivalence to Turing equivalence. The question requires both strict inequalities at every real.

`RR/Statements.lean` names the domain of the book's numerical oracle evaluator by `W`. The expression numbering and `exprAt_index` are in `stock/IU864RawRelativeOn871.lean`. The identity `W_index` and measurability `W_borel` in `RR/Interfaces.lean` apply to each fixed e. The pointwise characterization `W_exact` alone would not establish a uniform index. `Printed.sacks_operator` in `PrintedCheck.lean:42` retains both W and e in the quantifiers and substitutes the function equality. `Printed.sacks_program` at line 54 starts with one oracle expression c, chooses `exprIndex c` and only then considers A and i.

`RR.fixed_index` uses `RR.borel` and the everywhere c.e. witness e to obtain jump equality on a cone under strict increase there. `RR.sacks` evaluates it at the base of that cone, contradicting the reverse nonreduction in the second strict inequality. This specialization imposes no additional measurability requirement on Walsh's operator. The general result supplies no assertion of jump equality in the absence of the c.e. hypothesis.

## How the proofs fit together

| Printed passage | Internal modules under RR/ | Ordinary modules under RR/ |
|---|---|---|
| 42–92, inputs above a fixed parameter | ModelReader, ModelLawRecord, ModelJointLaw | Name, Cuts, Enumeration |
| 93–269, two endpoints and recovery | ModelSelection, ModelDomain, ModelShared, ModelJointWalk, ModelForwardMarks, ModelMarginal, ModelReadJoint, ModelJointRecovery | Slice, Kernel, Simulation, Reading, Reverse, Recovery, Saturation |
| 270–331, continuous representation | ModelWriteCuts and the representation modules | Separation, Point, Continuous |
| 332–445, law coding | ModelCubeLimit, ModelCubeLawMap, ModelCubeCatalogPoint, ModelCubeLowReply | LocalHull, Moments, LawCoding, Prepared |
| 446–528, effective extraction | ModelLawExtraction, ModelGridProgram, ModelGridRandom, ModelGridRecovery, ModelExtraction | Pullback, Decorrelation, Route, Avoid, Borel |
| 529 onward, cofinality and the jump | ModelCone, ModelComplete, ModelBoundary, ModelA43 | Cone, Jump, Borel, Sacks |

These are proof correspondences. The internal proof works with numerical tables and a positive recovery event. It does not require an ambient real-valued probability law in a nonstandard model. The two proofs of the internal conclusion share substantial intermediate results.

### Internal assembly in detail

1. `RR.Internal.cofinal_random` in `RR/ModelA43.lean:18` fixes an arbitrary lower bound b. Join b with the base of the raising cone. Apply `extraction` to that join **before** selecting g, E or R. This gives a name a, a null code D, the base and invariance facts off D and the universal extraction implication.
2. `select_common` uses `slice_selection` and the book's `printed_local_selection_measure_821` on this a. It fixes g and a single exceptional code E with good(E) contained in good(D). On that set F(a(x)) = [g(x)]. Its invariance statement concerns two good endpoints. A representative y witnessing strict increase has [y] = [g(x)]. Transferring x's named input through y ≤ₜ g(x) supplies both directions needed for strict increase of g(x) over a(x).
3. Apply `recovery` to precisely g and E. The proof constructs a joint field J and a program T. The shared-threshold estimates in `ModelShared`, the joint walk and endpoint estimates, and `forward_marks` yield the forward enumeration. The marginal estimates yield the reverse decoder. `shared_domain` puts both on one positive set. For the same record R the first enumeration reads R from the graph of x ⊕ g(x). The second reads that graph from R joined to the graph of x. The code of the graph and the source tape are distinct. No assertion about intermediate vertices is substituted for the two-endpoint condition.
4. The consumer from step 1 accepts this same g, E and R. Its `Cubical.random_tape` uses `grid_program` and `law_coding` at the fixed base. Every admissible catalog for the chosen tape yields the same law. The finite cube proof `cube_fixed_point`, the uniform answer bounds, the grid computations and `Energy.law_extraction` all use the model's own natural numbers. The outcome is a good x and a real r ≤ₜ g(x) random relative to a(x). The joint base guarantees b ≤ₜ a(x). This proves cofinality.
5. `cofinal_iff.mpr` uses `random_cone` with the invariant payoff and the internal game. This is the inference from cofinality to a cone. `jump_on_cone` intersects the relevant cones and applies `relative_complete` with an input-specific c.e. index. The completeness proof uses a prediction test and a finite patch below a test level.
6. The second assembly `ad_via_law` assumes failure for a contradiction. `Assembly.recovered_of_not_AD` produces a base and a failure for every proposed tape. `no_recovered_failure` first fixes the tape from `Cubical.tape_choice`, then uses that failure at the fixed tape and applies the returned implication to the very parameter of its joint field. The produced random contradicts the same good point's nonexistence clause.

The direct proof uses the unchanged `Recovery` and `Extraction` propositions from `RR/ModelContract.lean`, both proved as theorems. The additional handoff declarations in `GridBridge.lean`, `LawProgramBridge.lean` and `BumpNames.lean` are audited separately. Their availability as imports does not establish that the main term uses them. In particular the direct term uses the grid proof itself. The stronger general bump-name theorem is auxiliary.

### Ordinary assembly

`RR.Laws.prepare` uses the actual Borel lift. The slice proof recovers a parameter on a positive set and obtains a continuous-degree representation. The fixed point encodes laws for the chosen observables. `RR.relative_random_extraction` gives one operator with an almost-sure computation and avoidance assertion at the prepared parameters. `RR.cofinal_random` takes the intersection of the good events at that base, selects one sample, and proves an actual Turing reduction by the graph equivalence. The proof then uses `RR.random_cone` and `RR.jump_on_cone`. The almost-sure assertion alone is never used as a cone assertion.

## Machine-readable atlas

* `evidence/modules.tsv` gives each source, its SHA-256, origin layer and direct imports. `evidence/providers.tsv` lists the stock provider dependencies. `stock.tsv` includes the original public paths and eleven unused inventory entries.
* `evidence/terms.tsv` gives the owner, declaration name, kind and direct local references from actual kernel types and bodies. Constructor and inductive connections are included for replay. `evidence/reach.tsv` reports the transitive local closure for each listed endpoint. `evidence/use.tsv` gives per-module counts. These counts include definitions and generated names. They are neither counts of handwritten lemmas nor counts of all Mathlib imports.
* `atlas.py` checks that both producer names occur in the direct internal proof, that each producer is independent of the other, and that the second proof goes through the recovered-run alternative. It also checks the law coding, jump, selection, cone and historical specialization paths. The kernel and axiom procedures are described in README.md.
