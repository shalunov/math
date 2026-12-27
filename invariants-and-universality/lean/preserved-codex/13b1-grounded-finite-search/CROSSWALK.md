# The finite search at §13.B.1, line 3436

The reference is [Geometry-of-Measure-Extensions.tex, line 3436](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L3436) in the proof of `geo:t:positiveborel`, lines 3393–3491. The exact manuscript pin and Git blob are recorded in [manuscript.tsv](manuscript.tsv). This delta covers the internal finite search and the criterion for old witnesses only.

## Interface with the prior stage

The previous release gives `IU13B.Factor.stage_factor` and `IU13B.Factor.analytic_test`. The former constructs the assignment order and proves the antichain conclusion through `Factor.maximal`. The latter interprets analytic failure for an external presentation via `Factor.Escape`. The new [stage_search](src/IU13BTGroundTree.lean#L38) invokes the very same `maximal` with the same ground, order, generic and alignment. It applies [search_tree](src/IU13BTGroundTree.lean#L18) to the returned enumeration and common assignment. No family of outer presentations occurs in the tree construction.

The ambient structure is the supplied transitive ZFSet ground with `ModelsGround`, `SequenceFragment`, `Separates` and `Replaces`, and the actual assignment order with `Assigned`. The independent construction takes a member of that order, membership of the serial tape, range equality with Y and coverage of the listed commitments. The enumeration of the assignment graph is chosen from its existing internal enumeration. The construction works for any such choice. No canonicity of that enumeration is claimed.

## Proof map

All names below are in `IU13B.Search`. Each row refers to the same step at line 3436.

| File | Principal declarations | Verified fact |
| --- | --- | --- |
| [Basics](src/IU13BTBasics.lean), [Serial](src/IU13BTSerial.lean) | `vector_iff`, `decode_iff`, `entries_mem` | Finite lists have numerical indices. Cylinder answers to the serial queries identify the exact second condition. Separation inside the original carrier bound recovers the full indexed sequence in M. |
| [Frames](src/IU13BTFrames.lean), [Assignment](src/IU13BTAssignment.lean) | `key_inj`, `banks`, `shape_iff`, `listed`, `aligns_iff` | A letter stores a width d and k pairs of subsets of d. The list index i specifies the current second condition. Each earlier graph index l below i is tested for agreement on the first i label bits whenever the inputs still agree through d. |
| [Compare](src/IU13BTCompare.lean), [Certificate](src/IU13BTCertificate.lean) | `reject_iff`, `finite_reject`, `test_iff`, `certificate_iff`, `level_certificates` | The two directions of the original compatibility criterion are exhaustive. A failed prefix comparison has the empty certificate. Otherwise the encoded commitment index, new term and disagreeing output bit witness failure. Both codes are in M. Evaluation uses finite cylinders at the actual clopen depths. Certificates can be recovered from passing letters without adding fields to them. |
| [Levels](src/IU13BTLevels.lean), [Coherence](src/IU13BTCoherence.lean), [Tree](src/IU13BTTree.lean) | `levels_mem`, `overlap_iff`, `pass_iff`, `tree_mem`, `node_iff`, `truncate` | The level set and tree are actual elements of M obtained by scoped membership formulas. Width exceeds the index and suffices for the comparison. Distinct inputs must already be distinguished in each row. All overlapping windows agree, even if widths decrease. |
| [Words](src/IU13BTWords.lean), [Path](src/IU13BTPath.lean) | `spell_inj`, `words`, `prefix_closed`, `path_iff`, `prepend_mem`, `old_path_iff` | The tree is exactly the root and coded words beginning with a stem and arity. Every truncation, including the empty word and header alone, belongs. Insertion and deletion of the header preserve internal sequence membership. |
| [Branch](src/IU13BTBranch.lean), [Read](src/IU13BTRead.lean) | `branch_iff`, `diagonal`, `fixed_labels`, `complete_labels`, `read_tapes`, `bad_of_branch` | Widths tending to infinity determine a coherent pair of tapes at each row. Separation on the coded branch recovers each tape in M. Tests at all indices force agreement on every assigned input. Injectivity permits a single total label function extending the assignment off the tuple. |
| [Offer](src/IU13BTOffer.lean), [Select](src/IU13BTSelect.lean), [Schedule](src/IU13BTSchedule.lean) | `distinguish`, `old_offer`, `select_mem`, `schedule_mem`, `branch_of_bad` | An old bad tuple supplies a wide enough letter at every level by finite separation from the graph entries due so far. Only the auxiliary choice relation uses its full rows. The ground sequence fragment chooses these letters internally. Their common rows ensure coherence. This also handles arity zero. |
| [GroundTree](src/IU13BTGroundTree.lean) | `old_path_exact`, `search_tree`, `stage_search` | Existence of a path whose sequence code belongs to M is equivalent to failure of `Factor.Safe M a Y`. Thus the particular antichain supplied by the checked stage has no such path. |

## Boundary

The old-witness statement quantifies over all total label functions respecting a, requiring membership in M only for the committed inputs and their labels. The proof never assumes the full label function belongs to M. The full sequence code of an old path does belong to M.

The inference from absence of an M-coded path to absence of paths in the target outer setting remains open. It would require correct interpretation in that setting and a justified transfer of well-foundedness. There is no conclusion here that excludes `Factor.Escape`, supplies a rank, proves the iteration or establishes the numbered relative consistency theorem.
