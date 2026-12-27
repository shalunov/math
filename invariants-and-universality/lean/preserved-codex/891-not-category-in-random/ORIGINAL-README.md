# §8.9.1 · Excluding CategoryInRandom

The scoped endpoint is IU891.Ordered.not_CategoryInRandom in
src/IU891NotCategoryInRandom.lean. For any IU823FO.Model M, ordered words
W and T on M and F in M.obj, IU823FO.AD M implies the negation of the
original IU891.Ordered.CategoryInRandom W T F. No reduction hypothesis is
needed. RandomInCategory, NoComputedInput and MissingSmallTest remain
outside this result. There is no claim of the whole ordered matching theorem.

## Argument

* IU891RegisterCode serializes each actual internal instruction by nested
  native pairing. Its tabulation has the model's own program length.
  The stack bounds every entry and each entry bounds its register index,
  so the successor of the encoded program bounds every referenced register
  and contains zero.
* IU891RegisterStep guards both the label and register access. An invalid
  label traps with a nonhalting test. Tags zero and one are the two halts.
  The other instructions use the native register window and the actual bit
  oracle. IU891RegisterMatch proves preservation of agreement at all
  positions in the window and excludes a halt at any physical step.
* IU891TraceSimulation checks the invariant by internal induction with the
  coded simulation and supplied trace as parameters. The trace endpoint
  supplies the output tag and no earlier position can have halted.
  IU891ComputesToTLe uses internal least-number search and the native
  computation closure. IU891.Simulation.computes_to_TLe takes physical
  Computes on oracle.v and output.v to native TLe output oracle.
  No determinacy assumption enters the simulation.
* IU891ClassReadback identifies EClass with cls, proves the double formula
  computes internal addition of a number to itself and reads Interleave as
  join. IU891DegreeDomain separates the exact physical DegreeTuple domain.
  IU891NativeQuotient takes the unique native degree of a real member.
  Physical computations in both directions imply uniqueness. The resulting
  graph on all coordinates reads the original vector with the actual
  parameter list and the previously checked physicalRows.
* IU891PhysicalSection precomposes the given native section with this
  internal quotient map. IU891NotCategoryInRandom applies the published
  printed_8_8_4 with ReverseZF and ReverseAD on the same objects. Its event
  pulls back through fairAE_to_native. The result is fair equality of the
  given section to one fixed output. Word.tagged and Word.random supply
  precisely the parameters at the witness index. Intersecting with the
  witness's fair inequality for that output contradicts IU881.Freeze.realize.

## Checking and custody

The stock compiler is Lean 4.35.0 at eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
The original project manifests in pins fix Mathlib at
56a005855ea17e0b0958f73ec801ae140b0a1679 and the other packages.
The two coimport strict receipts record the retained environment and the
full co-import with IU884Whole before any new proof.

evidence/module-order.tsv gives 3566 modules in dependency order from
the actual binary imports of IU891CategoryAudit. Repeated direct edges
are coalesced. There are 2379 stock modules, 925 from the pinned Mathlib
package set, 251 project providers and 11 new modules including the audit.
Each non-stock source has its Git blob.

evidence/import-order.tsv gives detailed revision, path, source and local
object hashes for all 251 project providers and Mathlib.ModelTheory.Definability.
The 36 public sources freshly built from the immutable shalunov/math tree
23e16ae793aa8b227dc36b84d41a2916153701fe have their original strict
receipts here. All other inputs used unchanged retained objects. The
retained IU823Scope option is identified in its own row. No such option
was used for any new compilation. The forward, ReverseZF and ReverseAD
source blobs also match the respective public directories at the listed
revisions. The six retained fair inputs are pinned under IU891-fair-cover/src
by member blob and SHA-256 and by the prior archive SHA-256
703f3fbbdff588b39579690fbee8e6534ca89813b7871f8c7841d3663bcfebb4.
Retained and public source files are not duplicated.

evidence/source-order.tsv gives the new build order and hashes of each
source, local object, original strict receipt and separate named kernel
receipt. Each new module compiled with --trust=0 -DwarningAsError=true
and passed leanchecker -v under its own module name. The raw signatures
and transitive axiom reports for all 70 named definitions and theorems are
in receipts/IU891CategoryAudit.strict. The final entry also displays the
explicit universe-polymorphic endpoint. evidence/axioms.tsv summarizes the
reports. The only axioms used are propext, Classical.choice and Quot.sound.

evidence/constant-uses.txt records membership tests in the recursive
ConstantInfo.getUsedConstantsAsSet closure of the two specified roots.
SHA256SUMS covers every included member except itself.
