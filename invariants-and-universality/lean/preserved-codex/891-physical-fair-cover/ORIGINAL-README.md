# §8.9.1 · From physical fair covers to native tape budgets

The scoped endpoint is IU891.Cover.fairAE_to_native in IU891FairCover.lean.
It applies to every IU823FO.Model M with I equal to M.omega or a member
of M.omega. For any predicate p on M.obj, the published Internal884.FairAE
on prod I M.omega implies IU881.Fair for the event obtained by applying
p to physicalRows I z. The last check in IU891FairCoverAudit.strict shows
both local ReverseZF instances explicitly. No determinacy assumption is
needed. This is one direction only. CategoryInRandom and the full ordered
matching theorem remain open.

## Proof

* IU891PhysicalRows separates the actual graph of the cp addresses and
  the actual physical bit set. Theorems physical_sub, physical_bit,
  physical_row, physical_row_iff and physical_empty give subset, bit,
  row, uniqueness and empty-index readbacks on the original carrier.
* IU891CoverImage uses the original injection as a bijection onto its
  actual range A. The published bijection theorems transport the physical
  open set and bound to A. Separation lifts it to tapes by intersecting
  with A. Every internally finite support is bounded in the model's omega.
* IU891InactiveBits splits each prefix at n into the active positions
  A intersect n and their relative complement. The word chart records
  the active trace together with every inactive bit. One inactive word
  witnessing an accepted trace completes each tested physical array to
  a tape. Reassociation and the original cylinder comparison then bound
  all accepted words at that level.
* IU891NativeTail proves that the shift by k maps the ordinal m exactly
  onto the part of plus k m following k. It uses the original split_sum.
  The word product and finite cancellation remove a full power k factor
  on both sides. This works when either length is zero.
* IU891TaggedWords separates the actual tagged words. Seen words at each
  level are exactly the words forcing membership in the lifted open set.
  The internal embedding graph yields the native unique-value read.
* IU891FairCover uses internal finiteness of power k to obtain the cover
  denominator, proves the literal budget at every internal m, and supplies
  a hit for each exceptional tape.
* IU891FairCoverAudit reports all 44 new signatures and transitive axioms.

## Integrity and check order

The unchanged project manifests in pins fix Lean 4.35.0, stock commit
eb6cafb7290e8bd5f2937522d8d804f58f02bafc, and Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679. The receipt coimport.strict
records the initial joint import check before the new proof.

Use evidence/import-order.tsv for the unchanged providers, followed by
evidence/source-order.tsv for the seven new modules in row order. Public
paths are relative to shalunov/math except the Mathlib provider, relative
to leanprover-community/mathlib4. All 23 project providers were reused
unchanged and are pinned by revision, path, Git blob, source SHA-256 and
local object SHA-256. The three ReverseZF source blobs match the published
revision 59295ab08e2ee6b8c3cbe7c04fcdb4f707dea208.

The binary import graph in evidence/module-order.tsv has 3334 modules
in dependency order. It includes 2379 stock modules, 925 modules from the
pinned Mathlib package set, 23 public project inputs and seven new modules.
Repeated direct edges are coalesced. Non-stock entries have source Git
blobs. The closure excludes ReverseAD.

Each new module has an original receipts/*.strict compiler record with
trust zero and warnings as errors and a separate named receipts/*.kernel
record. The audit strict receipt contains the original transitive axiom
reports summarized in evidence/axioms.tsv. The only axioms reported are
propext, Classical.choice and Quot.sound.

The supplementary evidence/constant-uses.txt records membership tests for
selected names in the recursive ConstantInfo.getUsedConstantsAsSet closure
of the two indicated roots. The row equality uses IU881.row_spec. The
fair-cover endpoint uses the cp graph, the padded comparison, the original
native seen and budget predicates, and IU823FO.read. Both roots exclude
the alternative Internal884.Address and the two AD predicates.

SHA256SUMS covers the included files. No retained provider is duplicated.
