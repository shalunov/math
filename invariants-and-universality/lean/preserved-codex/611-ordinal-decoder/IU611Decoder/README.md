# §6.1.1 • Ordinal definitions and the remaining alternatives

**The numbered theorem is open.** The new endpoint is [IU611.L.languageObstructions](IU611ObstructionAnalysis.lean). It takes the actual first-order AD⁺ formula and the negation of the printed formula in a ZF membership model, and derives two explicit alternative failures in the constructed inner model. The first unresolved step is the production of an ordinal-indexed separating family for the kernel in the absence of an E₀ reduction. No axiom for either alternative is imported. There is no declaration named IU611.printed_qhc_6_1_1.

## Result and scope

The source is [A sharp bound for hereditarily countable objects, lines 15–95](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Choice-on-Quotients.tex#L15-L95), label `quot:thm:qhc`. [PinnedSources.tsv](PinnedSources.tsv) gives its Git blob and the reviewed coverage revision. Earlier progress reports in the two sibling packages describe their respective original scopes. The account here incorporates both.

The statement uses internal Cantor space C, Q = C/E₀ and T(a) = tc({a}) including a. HC consists of the objects whose T(a) is at most countable. W consists of all at-most-countable subsets of the internal ω₁. In ZF + AD⁺ including DC on reals, for arbitrary S ⊆ HC, one must show equivalence of no injection Q → S, a single function assigning a well-order on every T(a) for a ∈ S, and an injection S → W. Any countable order type is allowed. W attains the bound. Neither an external enumeration nor a definition of S is supplied.

| Manuscript lines | Lean declarations and status |
| --- | --- |
| 17–35, 37–46, 89–95 | In IU611, `F.adPlusH`, `F.statementH` interpret the full formulas. `qhc_verified` gives (2) ⇒ (3) ⇒ (1) and attainment at W. The direct game proof `noInjectionPower` suffices. No general ordered union claim is made. |
| 49–70 | In IU611Inner, `L.sharpHC` gives the actual ZF and AD⁺ inner model with the shared real and HC data. In this delta, [naturalModel](IU611NaturalUniverse.lean) proves the inner model itself satisfies V = L(P(C)). The proof uses agreement on internal syntax, stacks, truth, Def and hierarchy stages. The ambient model is unrestricted. |
| 72–75 | `Shared.problem` handles the empty case or constructs p onto S with kernel r and excludes an E₀ reduction. [invariantTests](IU611InvariantTests.lean) enumerates all invariant tests definable from each fixed ordinal-set parameter. The proof does not yet rule out two inequivalent reals passing the same tests for each choice of parameter. |
| 76–79 | Given separation, [Separates.shorten](IU611ShortTests.lean) selects the first distinguishing index for each pair and collapses the resulting subset. Its order type δ is a partial real image below Θ. `Kernel.pattern` gives the injection b. [injectionOD](IU611GraphEnvelope.lean) proves definability from one ordinal set U for every map from S to P(δ) in this range. This is the instance needed for b. It uses the infinity-Borel code for a real relation, [collapse](IU611RealCollapseOD.lean) and [reflection](IU611ReflectOD.lean). It does not require a general Woodin definability theorem. |
| 80–81 | [replaceTag](IU611TagTransfer.lean) translates between the two parameters and their single ordinal tag. [rootTag](IU611ActualPattern.lean) proves a and T(a) are OD from Uₐ using inversion of the actual injection and uniqueness of the rooted closure. |
| 82–83 | [CountableException](IU611PatternAssignment.lean) isolates a point x ∈ T(a) outside OD from Uₐ. Ruling this out is open. |
| 84–87 | [ordinalDecoding](IU611RelativeDefinitions.lean) codes a rank, internal formula and internally finite ordinal list into one ordinal and proves decoding functional. [IndexTable](IU611DefinitionTable.lean) collects the definitions up to the least sufficient bound. [coveredAssignment](IU611CanonicalOrder.lean) and [PatternData.assignment](IU611PatternAssignment.lean) give one graph on the entire covered part. `Inclusion.assignmentUp` is the unchanged ascent theorem. |

The bound and the decoder table are uniquely specified by their parameters. The native parameter-free reader takes this **table** as its root. The order uses the released `Native.order_spec_exists`, `order_spec_unique`, `order_spec_well_orders` and `order_to_original`. The table depends uniformly on U, b(a) and T(a). Replacement then forms the single assignment. The released `literal_simultaneous_of_ordinal_decoder` is preserved and audited. Its root is a itself, so this proof uses the lower-level native order theorems for the parameterized application.

## Exact remaining proofs

[Kernel.obstructions](IU611PatternAssignment.lean) and [counterexampleAnalysis](IU611ObstructionAnalysis.lean) give the following disjunction in the same natural ZF + AD⁺ model for a surjection p and its equivalence kernel r, with no reduction of E₀ to r.

1. `Indistinguishable` means no ordinal-indexed separating family exists. The kernel has an ordinal-set description, yet for every ordinal-set parameter there is a pair of inequivalent reals agreeing on all invariant tests OD from it. The missing result is the internal Hjorth alternative, [Chan–Jackson, Fact 5.3](https://williamchan-math.github.io/papers/disjoint_union_smooth.pdf#page=11). The paper's sketch uses local OD forcing and a cone ultrapower. Its embedding case is omitted. The checked test enumeration alone cannot infer separation.
2. `PatternException` includes actual separation below Θ, the associated injection b with one ordinal-set definition, the tag Uₐ and a countable T(a) definable from it with a member outside that same definability class. The missing result is the countable OD membership assertion [Chan–Jackson, Fact 3.3(2)](https://williamchan-math.github.io/papers/disjoint_union_smooth.pdf#page=8) in the internal interpretation.

Excluding both cases would contradict failure of the full printed conclusion. Neither has been assumed. The result does not establish (1) ⇒ (2).

## Source closure and receipts

The sibling IU611 and IU611Inner packages are preserved byte for byte, including their original manifests and transcripts. Only source and receipt files are distributed. All 80 prior source and object bindings were checked without recompilation. The 14 public inputs in [Public.pins](Public.pins) use paths relative to the repository's invariants-and-universality directory. [PUBLIC-ORDER.tsv](PUBLIC-ORDER.tsv) is the original native dependency table. [PublicBindings.tsv](PublicBindings.tsv) binds the exact additional sources and objects. The two shared modules CohenModel and IU611Ground come from IU611. The twelve public IU622 imports are dependencies of the released consumer. No §6.2 results were developed here.

Use Lean 4.35.0 at eb6cafb7290e8bd5f2937522d8d804f58f02bafc with its matching leanchecker. The project Mathlib pin is 56a005855ea17e0b0958f73ec801ae140b0a1679. No Mathlib modules are needed by these files. [Modules.txt](Modules.txt) orders 43 mathematical modules and one importing audit. [Inputs.sha256](Inputs.sha256) binds the sources, dependency logs and scripts. [run.log](original/run.log) records validation, commands, exit status and hashes. [bindings.tsv](original/bindings.tsv) records fresh bindings. Each compiler and stock kernel log is separate. The [importing audit](IU611DecoderAudit.lean) checks the exact obstruction, definition and decoding telescopes. See [raw output](original/IU611DecoderAudit.compiler.log) and [axiom report](original/axioms.log). Lean's metatheoretic classical choice adds no internal choice function.

For an independent verifier with the previously verified objects in BASE and INNER and additional public objects in PUB, run from this directory with Git, Python 3, Bash and stock Lean on PATH.

```bash
sha256sum -c Manifest.sha256
bash verify.sh ../IU611 "$BASE" ../IU611Inner "$INNER" "$PUB" recheck
```

For a fresh source installation, the sibling packages supply their ordered source lists and original recipes. Build the two sets of objects from their respective src directories in dependency order using the original flags and the first directory of objects on LEAN_PATH for the second. The supplied `build-public.sh "$BASE" "$PUB"` builds only the 14 additional public modules in a new directory. The verifier checks all dependency hashes before processing any new module. It creates a new output directory for receipts and uses a fresh temporary directory for the new objects.
