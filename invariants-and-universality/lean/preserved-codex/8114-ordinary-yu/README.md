# Borel tests for relative randomness · inv:t:yu

The ordinary mathematical equivalence is checked in Lean 4.35.0 on the original B, Y and universe-polymorphic U. This work does not formalize an interpretation in arbitrary models of bare ZF + DC or establish the consistency or truth of any of the three existence assertions.

```lean
import IUYuBorelEquivalence
#check InvariantsUniversality.Chapter8.YuRawCone8114.yu_borel_equivalence
#print axioms InvariantsUniversality.Chapter8.YuRawCone8114.yu_borel_equivalence
```

The conclusion is (B ↔ Y) ∧ (Y ↔ U.{u}) ∧ (B ↔ U.{u}), without assumptions. The admissible axioms are propext, Classical.choice and Quot.sound. The Borel base of U has arbitrary universe u. The input fields may vary even within an equivalence class.

## Proof and scope

* A finite table of numerical records verifies all nine constructors of the existing Expr evaluator. Every accepted row for tag c is an actual evaluation of c, and every such evaluation occurs in a valid finite table. This is proved by records_exact. Every natural row number is capped separately, so unusual numerical tags cannot exceed their share of the test budget.
* For any partial oracle program and any level, stage k is the exact union of length-k prefix cells with a recorded shorter output. The code is the actual sorted Encodable Finset code required by the clopen game. The interval differences use the same cells. If the stage has N cells its mass is N/2^k, so its integer digit N·2^(k+5) on scale 8·4^(k+1) is exact. A query to the original jumpTape detects a stage above a proposed dyadic upper bound. The least bound with no such stage approximates the full mass to one unit on this scale.
* The capped reader uses layer e+1 of row e for the initial level and an invalid word index for unused outputs. Its first-level cost is at most 1/2. For each valid test the corresponding row passes its cap at every stage. The remaining levels of the new test are empty. The original IsUniversalTest requires coverage of failures at the initial level. The proofs real_first_layer and real_jump_mass supply the two actual inputs to B_implies_Y_of_numerics.
* For every Borel field, a sequence of measurable-by-open rectangles codes the complement of a compact subfield with uniformly small omitted mass. The countable union step uses a measurable least truncation on each section. A measurable positive choice is read as the exact treeBody tape. Successive first failures have geometric mass by the conditional tail law on fair cells. A pair register of cut lengths lets the actual oracle enumerate these events at a computable sequence of test sizes. The proofs positive_codes and positive_tail supply both inputs to Y_implies_U_of_tree_inputs.
* Existing game, jump, involution, word, least-program and reverse-implication objects were imported unchanged. No external private donor, comparison with an unavailable numbering, or global determinacy premise was used.

## Source and evidence

The package contains the 14 new modules and the 21 retained non-public source modules in the final import closure. Source bytes are unchanged from the checked files. The original standalone private inputs and all object files are omitted. The two CK derived ports are included for the owner's scoped project use. The earlier auxiliary IUYuReachable module is preserved in the workspace but unused here.

Use providers.tsv in order for the public source paths, included source names, all project import edges, byte counts and object identities. Public paths are repository-relative at the stated shalunov/math revision. The 32 LeanPool modules keep their verified order. evidence/pins.txt identifies the exact print, toolchain, Mathlib and upstream package revisions. The public 864 file supplies source provenance only. Loading it alongside 871 would duplicate recursion declarations.

The original commands for the 14 new modules are recorded in evidence/strict-and-kernel.txt. The separate Audit and Trace files are fresh import checks. Their outputs contain actual types, declaration and axiom checks, and a traversal from the final proof to the original receivers, determinacy and Lusin–Novikov. The traversal follows project declarations and stops at stock dependencies. The full axiom checks use Lean collectAxioms. The retained receipts are the earlier outputs, including the earlier independent auxiliary check. The verification record and unchanged manifest document preservation. SHA256SUMS covers every other file in this package.

### Public scope and receipts

The checked result is the ordinary classical equivalence of Borel determinacy, the randomness principle and the uniform basis statement. It does not supply a separate restricted ZF+DC interpretation of the entire printed equivalence. The 59 immutable public bindings and all included Lean sources were verified. Private paths in the original toolchain receipt are elided, with the original digest stated.
