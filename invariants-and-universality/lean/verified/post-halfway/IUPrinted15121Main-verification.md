# §15.12.1 full printed theorem: verification

The [printed statement](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L2313-L2320) has four host minima and two countable categoricity conclusions. The [checked source](IUPrinted15121Main.lean) also preserves the two distinct complete theories and the original companion semantics. Its exact Git blob is `f040267bbd39cf187f3d28ea8d544790de7ac39d`; SHA‑256 `e160acef941d7b0c6ede2f08e99e08d3e85a3ac40b84d9d09fa9b867260fddf5`.

Use Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and the public [canonical order](../../preserved-codex/15124/order.tsv), then [canonical categoricity](../components/IU15121CanonicalCategoricity.lean), then the new main receiver. The original build checked all 104 public donor identities before compiling. The new receiver compiled without warnings; unchanged donors retained historical lints.

### Named kernel replay

```text
leanchecker -v IUPrinted15121Main
replaying IUPrinted15121Main
exit 0

leanchecker -v IU15121CanonicalCategoricity
replaying IU15121CanonicalCategoricity
exit 0

leanchecker -v IU15124Canonical
replaying IU15124Canonical
exit 0
```

### Exact `#print axioms` output

```text
'InvariantsUniversality.ResidualDetector.printed_main_15_12_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'InvariantsUniversality.ResidualDetector.printed_companion_cofinal_15_12_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'InvariantsUniversality.ResidualDetector.printed_companion_models_iff_ec_15_12_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'InvariantsUniversality.ResidualDetector.printed_companion_model_complete_15_12_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

No mathematical or nominal blockers remain.
