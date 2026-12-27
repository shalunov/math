# Ordered matching §8.9.1 · Random output with a last category supplier

IU891.Ordered.not_RandomInCategory in src/IU891RandomExclusion.lean
excludes the original RandomInCategory W T F for every IU823FO.Model M,
original words W and T, and F in M.obj, under IU823FO.AD M alone.
The witness is the declaration from IU891Gates, Git blob
e8dc7999810dee4e1d64382a2f2fb44a8a81347c. The statement and proof
use the retained IU891.Timed.structureOf M. This result covers one
necessity argument in inv:t:mixed, InvariantChoice.tex lines 1369–1378
and 1454–1504, manuscript commit 6fcbf322f7427c66d562949b1380a8b2cf5c36c9.
The other alternatives and the full numbered equivalence are outside
this proof.

## Argument

1. IU891RandomHull codes the open complements of an internal closed
   exhaustion. At a pair of indices it marks exactly the cylinders
   contained in that open row. ListsWords and ListsPairs.hit recover a
   mark for each point in the open row. PairAt.unique and the two graph
   uniqueness properties give the converse even with repeated entries.
   The membership formula Reads decodes the intersection uniquely.
2. IU891RandomChoice enlarges each first-arm witness by the actual
   null_complement_exhaustion. The larger sets still cover by monotonicity
   of FirstGood and large_mono applied to the exact cut on the history
   domain. Internal choose_reals chooses a graph of names. ZF.makeMap
   recovers the corresponding graph of null sets using unique decoding.
3. IU891RandomMeet applies IU892Transfer.first_arm to the bank with its
   fixed schedule and law. ZF.collect and null_sequence give one null
   union. A second graph contains the exact FirstGood sections on H
   for this same union. ordered_meets gives a large event of histories
   where every bank entry succeeds.
4. IU891RandomLeaf obtains a typed history in any such large event by
   Omega.induct on a formula expressing existence of a node at a given
   level. A category miss leaves a point by outside_three. A probability
   miss cannot be the entire space since the normalized value is positive
   at 0/1, contradicting null_avoid. The induction uses the checked
   child_data at the same internal index, including nonstandard lengths.
5. IU891RandomExclusion fixes the original selector graph from
   uniform_eligible. Graph uniqueness at bank_entry provides MapTo
   and ManyThin for the actual read. The existing tests already pull
   the target parameter back to the fair tape. The common null event
   is avoided by null_borel_to_native for this same coin graph. Applying
   the original escape clause, meet_two and leaf gives one history and
   one identical read where FirstGood both holds and fails.

## Verification

The retained toolchain is stock Lean 4.35.0, Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679. The original toolchain,
Lake files and manuscript marks are in pins/. The initial same-model
co-import is recorded in receipts/coimport-branch.strict. Each of the
five new production modules and the audit has its own compiler log
with --trust=0 -DwarningAsError=true and independent named leanchecker
-v receipt. The inherited IU823Scope option belongs only to that older
provider. No earlier module was rebuilt.

* evidence/source-order.tsv gives new source order, Git blobs and
  SHA-256 values of sources, objects and the original receipts.
* evidence/module-order.tsv lists the 3,975 modules in dependency
  order with direct imports read from installed Lean objects.
* evidence/import-order.tsv gives provider paths, immutable pins,
  source and object checksums. Repository paths refer to shalunov/math.
  The fixed-prefix source rows refer to the verified original archive
  IU891-fixed-prefix-uniform.tar.gz by its SHA-256
  4635f8e6581d2c473b570e03b32b361819b0cf7fa144bf1eee342eed1ae45b4d.
  The reverse-null source rows refer to commit
  50fa237205c1c94dd0fbd892452e43d6ab163574. The first-arm provider and
  null-sequence tools are pinned at cfacdbc92e354d4e8bb69b31e30f2c812b5ec7af.
* receipts/IU891RandomAudit.strict records all 17 named signatures,
  their transitive axioms and the explicit terminal signature.
  evidence/axioms.tsv reports only propext, Classical.choice and
  Quot.sound. evidence/constant-uses.txt records selected transitive
  dependencies of the terminal. It includes first_arm and excludes
  second_arm, the other alternatives and sorryAx.

Only the new Lean sources, original verification records, pins and
manifests are included. SHA256SUMS covers all other archive members.
