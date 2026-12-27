# §6.1.1 · Local generic chains and countable OD sets

This source delta advances the forward implication in [A sharp bound for hereditarily countable objects](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Choice-on-Quotients.tex#L15-L95). **The printed theorem remains open.** The new terminal declarations are IU611.Hjorth.pointwiseProgress and IU611.Hjorth.languageProgress. The exact residual mathematical statements appear below. No new proof assumes either of them.

## Statement and proof correspondence

* Lines 15–35. The variables range over one IU16410.Sets structure satisfying IU611.ZF, including the first-order separation and replacement schemes. TC contains its root, and HC asks for an injection of that closure into internal omega. Cantor uses graphs from omega to two, Quotient uses eventual equality, and IsW includes every at-most-countable subset of internal omega one. Simultaneous requires a single graph assigning well-orders of the full rooted closures, with no order-type restriction. The positive determinacy sentence uses internal natural games, DC on reals, ordinal pullback games below Theta and well-founded infinity-Borel codes. The audit prints these definitions and checks the literal Binding621 arrow against forwardIff under AD. This proves equivalence with the first-order target, leaving the arrow itself open.
* Lines 37–46 and 89–95. Frozen noInjectionPower and qhc_verified give (3) implies (1), (2) implies (3), and attainment at W. The ordinal encoding retains the order type and root and uses maximum then lexicographic comparison of pairs.
* Lines 49–75. pointwiseProgress takes any given C, Q, S satisfying (1) and a failure of (2). It applies the existing sharpHC and uses the actual internal relative hierarchy with seed tc({P(C)}). The result preserves the same three sets under inclusion. The inner model has AD⁺ and the literal surjection to S, its kernel, and no reduction by Kernel.noReduction. languageProgress composes directly with the checked Martin.languageResult. Neither result assumes naturality of the starting universe.
* Lines 74–76. In the indistinguishable arm, OracleNumbers through OracleHierarchy transport the computation language in both directions across the inclusion. In particular, an internal oracle has all lower reals in the inner model. The degree itself is present, and degreeHierarchy proves equality of the classes generated with the degree and with the single oracle. ODOperations through ODHierarchy show that every element of this local class is OD from the ordinal-set code and that real. GuessGame, Reply and Blocked prove countability for a well-orderable family with definable separating binary tests on omega. An I win injects Cantor space into an ordinal. A II win gives each member a finite position blocking every correct next answer, coded by a natural number. The proof uses internal induction and internal word codes.
* LocalSize applies this argument to the local Cantor space and closes the size bound under internal power sets and squares. Dependent and Generic construct actual internal descending chains by DC on reals. Saturation, Refine and Rectangles define the local OD conditions on points with inequivalent twins and the product restricted to rectangles containing an equivalent pair. Every such rectangle also contains an inequivalent pair. It can decide both bits at a prescribed coordinate and force different bits somewhere. Limits through ProductWorld prove that from **every** such starting rectangle on the cone, one chain meets every dense family in the local model. Project shows that any two given local one-coordinate dense families are met at a common stage. Each chain determines two unique distinct Cantor reals. These statements concern the specified restricted product.
* Lines 76–87. PatternData retains the actual separating map and its one-ordinal-set definition. The frozen injectionOD proves this instance, with rootTag and replaceTag supplying the parameter change. MinFailure and Omission use internal Foundation to isolate the OD set of membership-minimal non-OD points in T(a). Its members have only OD elements, so any nonempty OD subcondition splits by an OD membership test. The conditions and all OD dense families are countable by the game. Every point meets every OD dense family. A missing definition yields one internal descending chain meeting all those families while missing every point, with empty intersection. The tag, original root and transitive closure are retained. PatternData.assignment and Inclusion.assignmentUp remain available for the final least-definition orders.

## Unproved obligations

Inside the natural inner model, the first missing head for the product arm is

```lean
∀ {M : Sets.{u}} [ZF M] {c r : M.obj}, Natural M c → ADPlus M → Cantor M c →
  EquivalenceOn M c r → FusionGap M c r → Reduction M c r
```

The chain construction does not establish kernel inequivalence of the two limits. The missing proof needs the interpretation of the coded relation at generic limits and a coherent binary fusion producing one internal map constant modulo the kernel on eventually equal branches and separating branches differing infinitely often. [Chan–Jackson, Fact 5.3](https://williamchan-math.github.io/papers/disjoint_union_smooth.pdf#page=11) omits this construction.

The missing countable OD membership step can be stated directly as

```lean
∀ {M : Sets.{u}} [ZF M] {c w t : M.obj}, Natural M c → ADPlus M → Cantor M c →
  Ordinals M w → M.isTrans t → M.AtMost t M.omega → OD M w w t →
  ∀ x, M.mem x t → OD M w w x
```

It suffices to rule out Omission for these same inputs. Genericity alone supplies no intersection theorem. [Fact 3.3(3)](https://williamchan-math.github.io/papers/disjoint_union_smooth.pdf#page=8) is the relevant reference. Neither IU611.printed_qhc_6_1_1 nor a proof of HCForward is declared.

## Verification

Use stock Lean 4.35.0 at eb6cafb7290e8bd5f2937522d8d804f58f02bafc. The project Mathlib pin is 56a005855ea17e0b0958f73ec801ae140b0a1679. The actual import graph uses no Mathlib modules. Pins.tsv records immutable Git identities for the manuscript, downstream type, public native consumer and public computation inputs.

This is a delta over the unchanged IU611, IU611Inner, ordinal decoder and Martin packages. Their manifest SHA-256 values in that order are

```
81d476b56f8d54ae8974aa34e96ae4c154ccabfc6261a8c875138d72e8f91782
cc49439b3a5ac7d505d19250dcbbefe14ca586bbdae9c26e3d2694c5014106ac
027a7f8a962fbda815c001aaefc2e7d50afc378ffe0553eb214554fbce538d10
f933bf60de86f67338c985e674dcf7aae04f13f4307d20055b2d92592af3b822
```

The verifier requires those packages with their already checked objects. BASE, INNER, THIRD and FOURTH are the four source roots. BO, IO, TO and FO are the respective object directories. PO and PUB hold the third and fourth packages' public import objects. No old build is performed.

```bash
sha256sum --check Manifest.sha256
./verify.sh "$BASE" "$BO" "$INNER" "$IO" "$THIRD" "$TO" "$PO" "$PUB" "$FOURTH" "$FO" recheck
```

Inputs.sha256 binds the new Lean sources and tools. Modules.txt gives the order. The original directory contains the ordered 204-module source closure with frozen object hashes, the new source and object bindings, raw strict compiler and named kernel logs, and the axiom audit. The build uses a fresh object directory, trust zero, one thread, warnings as errors and both implicit settings off. Each kernel log must name exactly the intended module. Classical.choice in Lean does not supply a simultaneous enumeration in the membership model.
