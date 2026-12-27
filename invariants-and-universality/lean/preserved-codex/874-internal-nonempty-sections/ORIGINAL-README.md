# Internal finite-row closed sections for §8.7.4

This is a checked partial result on the original membership-model carrier. The entry point is IU874.Link.nonempty_sections in src/ChartNonempty874.lean. It applies to any internal complementary events on the entire row space of a nonempty internally finite index. It needs IU874.ZF, IU874.AD, the original binary graph space, internal finiteness with a member, the full array space and the complement identity. No regularity, fair-law, or sampler premise is added. The theorem returns an original OpenEvent, a nonempty internally finite multiplier and the original level-by-level AtMost conclusion, with the outside lying in one of the two events.

The expanded type is in receipts/ChartProofAudit874.compile, lines 2014–2041. This result does not prove the matching equivalence or give whole-theorem credit.

## Mathematical checks

1. PairedAD874 and ScriptAD874 translate strategies in both donor formats using internal histories and full scripts. Model874 interprets the SmallTests ZF schemes on the original membership relation.
2. Interleave874 through ChartCut874 construct the maps in both directions, including their internal graphs. The cutoff at n on every row is the cutoff at k times n on the single stream. All ordinals belong to the given model.
3. ChartRead874 through ChartProbability874 identify the actual lifted graph, Borel family, rational comparisons, sums, normalization and continuity from below. ChartNative874 establishes Fine from cylinder masses. ChartSection874 derives absence of atoms. ChartProbability874 applies the public arbitrary completion theorem.
4. ChartWeight874 through ChartFair874 sum over an internally enumerated finite union of distinct cylinders, including zero terms, and prove IU892Transfer.Fair for the lifted IU862.Native.Bridge.NativeFair law. ChartFair874 also proves unique native existence with completion on every internal subset.
5. ChartSection874 applies positive_monochromatic on the pulled-back subset of the same Cantor space. ChartCapacity874, ChartPay874, ChartBound874 and ChartMass874 convert a strict dyadic lower witness to an internal injection at every level, using one nonempty multiplier. ChartNonempty874 discharges the law premise with the proved donor identity.

## Limits and integration

The outside bound is the expanded body of PositiveOutside at Gain874.lean line 12. Together with either final disjunct it supplies the corresponding expanded ClosedMass of Amplify874.lean line 12. In the original NoClosedSplit of Obstruction874.lean line 12, the two negative ClosedMass fields conflict with that alternative when the row space comes from ConullFamily. No compiled application of the named obstruction theorem is included. The earlier empty case, the degree and support arguments, the two stabilizers, the residual ultrafilter and both matching implications are outside this checked endpoint.

This closure was isolated following an accidental workspace name collision affecting four older paths. The old source and object identities at issue are recorded in the manifest and excluded from this package. They must be restored and verified before using the older combined closure. No prior archive was accessed.

## Reproduction

Use the stock Lean version and Mathlib pin in Manifest-Chart874.json. Use the matching dependency revisions in public/mathlib/lake-manifest.json and the Mathlib.ModelTheory.Definability import closure. The cache inventory records the installed Lean objects and their sources, including extra support files. The two public donor trees are pinned by repository revision, exact path and Git blob for every module in public/order.tsv.

Build src/CohenModel.lean first as CohenModel.olean. Build the 447 pinned public sources from their original bytes in public/order.tsv order, with CohenModel, stock Lean, pinned Mathlib and its packages on LEAN_PATH. The exact per-module donor commands and digests are in public/log/checked.jsonl. The unmodified public IU823Scope file emitted two unused-variable warnings. Public providers were built with trust zero. The stricter warnings-as-errors check applies to every new module.

For a fresh build, use the remaining rows of order.tsv in order with the original local object directory, public objects and Mathlib object paths on LEAN_PATH. From src, the compilation command for each new module M is lean --trust=0 -DwarningAsError=true -j1 -o ../obj/M.olean M.lean. This run consumed the pre-existing 21 frozen objects without recompiling them. A second strict pass matched the 46 new module receipts and the audit output. Run the exact named stock leanchecker command in the first line of receipts/ChartNamed874.kernel. Compile ChartProofAudit874.lean with the same strict flags, omitting the object output option. The audit lists all explicit new source declarations, five public endpoints, their transitive axioms and the printed declarations with proof terms hidden.

No compiler, object binaries, external package trees or previous archives are bundled. The prepared source order and raw receipts are sufficient to identify every input to this scoped proof.
