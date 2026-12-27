# Ordered matching §8.9.1 · Excluding MissingSmallTest

The print reference is shalunov/math at
6fcbf322f7427c66d562949b1380a8b2cf5c36c9, under
invariants-and-universality/Source/InvariantChoice.tex,
inv:t:mixed, lines 1369–1378 and 1494–1503.
This delta covers the inversion where the category output precedes the
random output, and the supplying random site precedes the category block
in the source. The scope ends with this branch.

## Result

IU891.Ordered.not_MissingSmallTest in src/IU891MissingExclusion.lean
takes arbitrary original IU823FO.Model M, words W T and F in M.obj.
The only proof argument is IU823FO.AD M. The conclusion negates
IU891.Ordered.MissingSmallTest W T F as defined in IU891Gates,
Git blob e8dc7999810dee4e1d64382a2f2fb44a8a81347c.

The intermediate IU891.Timed.Missing.small_test takes a source category
block k, a site (b,s) with b < k, and a map g whose sections are maps
from Q to Q with comeager avoidance of every level on a Big prefix event.
For any baseReal it gives a single internal L witnessing both
NullOutputs baseReal L and PrefixDetection W b k s.v g L. The final
application uses the original categoryShort W T F i and T.par j t.
The small-tests interpretation is IU891.Timed.structureOf M throughout.

## Proof and source order

1. IU891MissingRepresentative applies §8.2.1 to the internal relation
   of belonging to the quotient output. Fixing a representative off
   the code error fixes its E₀ class, giving meager point fibers.
2. IU891MissingTest uses fixed_prefix_uniform on the literal replay.
   The resulting table supplies one total test and ManyThin.
3. IU891MissingRow decodes the raw supplier row and verifies its
   bound via vector_get and join_r. Inverting a countability injection
   at its image gives an internal sequence with a default. The proof
   uses avoid_lower, fair_all and row_fair for the original row address.
4. IU891MissingTower proves Avoids by internal backward induction.
   Only the random step b needs the countable-set estimate.
   Appending at a later index preserves the read at b.
5. IU891MissingReadback separates the relation on raw pairs using
   their characteristic graphs. Its vertical sections give NullOutputs
   by mixture dominance. Three meager errors leave a last argument that
   realizes the required Detect at a good terminal history.
6. IU891MissingDetection applies the two original ultrafilter decisions
   to a hypothetical failure of PrefixDetection. The resulting negative
   prefix passes to the ordered tower. Two meetings and a typed leaf
   give the contradiction on that one replay.
7. IU891MissingExclusion fixes the original sampling law and applies
   IU892Transfer.second_arm to this test, supplier graph and pushed ν,
   with the same fair μ used in the schedule and all replay steps.
8. IU891MissingAudit checks names, types and transitive axioms.

## Verification and custody

Stock Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679
are pinned in pins/ with the original project manifests and input marks.
The prior installed proofs were used unchanged. The seven production
modules and audit each have an original --trust=0 -DwarningAsError=true
compiler receipt and a separate leanchecker -v receipt in receipts/.
The inherited IU823Scope linter option in the provider table applies
only to that frozen provider. receipts/coimport-branch.strict records
the initial compatibility check. receipts/IU891MissingAudit.strict
includes both terminal signatures with explicit parameters and universes.

evidence/source-order.tsv records all eight new sources, imports, Git
blobs, and SHA-256 hashes of sources, objects and both receipts.
evidence/module-order.tsv lists 3,998 modules from installed object
headers in dependency order. evidence/import-order.tsv gives provider
pins including public revisions and paths. The seven mixture imports
are bound to the retained IU891-oracle-mixture.tar.gz by SHA-256
6f13c2b91b487ab36d08d9c889da5f1d6749044d9a4e3779be4ef4f4b4cbd3ea
and to their individual Git blobs and source, object and receipt hashes.
The mixture endpoint has Git blob db5154f653ebdbb2f6469cd6d789dd4255425d8e.
This archive contains only the delta, evidence, manifests and receipts.

evidence/axioms.tsv reports the transitive axioms of 42 declarations.
The terminal uses propext, Classical.choice and Quot.sound.
evidence/constant-uses.txt records selected dependency tests from a
recursive traversal of the terminal declaration, including second_arm,
oracle_mixture_law and fixed_prefix_uniform. The traversal excludes
sorryAx, first_arm, NoComputedInput and OrderedMatching.
SHA256SUMS covers each other archive member.
