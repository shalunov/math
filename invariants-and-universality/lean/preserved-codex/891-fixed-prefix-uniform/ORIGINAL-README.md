# Ordered matching §8.9.1 · Uniform choice on an ordered prefix

The manuscript is shalunov/math at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9,
invariants-and-universality/Source/InvariantChoice.tex, inv:t:mixed,
lines 1369–1378 and 1454–1504. This component concerns only uniform choice
over a fixed prefix in the RandomInCategory argument.

## Checked conclusions

IU891.Timed.fixed_prefix_uniform uses an arbitrary IU823FO.Model M,
its internal AD, the actual fairCoin graph μ, a word W, and a length n
in the model's omega. For a Large event A in the given schedule and a
relation R with a bit-graph value at every history in A, the result
gives a single internal MapTo graph L on all histories and a Large
event B. Every history x in B belongs to A and Get R x (read M L x)
holds. The selector lemma works for all internal n. The length bound
n ≤ W.n enters when replaying the original word.

IU891.Timed.passed_large proves that a word-law member at such a length
gives a Large event of accepted histories. It compares accepted nodes
with the terminal tower by internal backward induction, using Step.mono
only in the direction needed for inclusion.

IU891.Timed.uniform_eligible applies both results to the actual
RandomInCategory witness. It first uses the empty exception and fixes
the site, law, large set D, and graph L. On D, the assigned codes are
eligible and good for their original sections, and every indexed test
is thin. Each test has the required MapTo and ManyThin properties.
For every subsequent exception avoided by native Fair there is a large
refinement on which each history has a bank entry failing FirstGood
for that exception. The graph L stays fixed throughout. The first-arm
countable null-set argument, the exclusion of RandomInCategory and the
whole numbered theorem remain outside this component.

## Construction

* Children identifies a child with the original append, verifies
  restriction and last-coordinate readback, and defines evaluation
  using the retained total reader.
* Response constructs an internal total last-coordinate relation with
  a fixed empty real off A. The actual §8.2.1 selector supplies the
  evaluation code. Its measure exception uses small_iff, bound_iff,
  thin_to_fair and native_outer_null for μ. Its category exception
  uses error_meager.
* Events and Section build the graph of successful events indexed by
  valid codes. Separation expresses the earlier relation by the literal
  Step formula. The two small exceptions are combined at the same tag.
* Glue combines an earlier table with last-coordinate evaluation.
  Prefix expresses the induction invariant by the membership formula
  principleD and applies Omega.induct with all event and relation
  parameters quantified internally. No enumeration of internal lengths
  in the metatheory is involved.
* Passed and Client handle the ordered tower, the exact thin section
  cut, and the fixed graph before the later exception. The only meet
  needed there is of two events for the identical prefix.

## Verification and provenance

Stock Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The original project files and manuscript marks are in pins/.
The initial co-import record is receipts/coimport-uniform.strict.
Each of the eight new production modules and the audit has a separate
receipts/<module>.strict with --trust=0 -DwarningAsError=true and
receipts/<module>.kernel with a named leanchecker -v check. The inherited
IU823Scope option in the provider manifest applies only to that old module.

evidence/source-order.tsv lists the new sources in build order with Git
blobs, source and object hashes, direct imports, and compiler and kernel
receipt hashes. evidence/module-order.tsv lists the full import closure
read from the installed objects. Through the audit there are 3,884 modules,
including 2,379 stock, 925 Mathlib package-set, 547 retained public,
18 timed, six budget and nine new modules. IU891TimedRealization was
loaded only for the initial co-import check. evidence/import-order.tsv
binds the project providers to repository paths and revisions, Git
blobs and source and object digests. The two retained packages are
pinned to e5bbc73f0eb966afc8b8aaa679167be807395871 and
9f474181634ca490bd666661aff1bbeb967bade2 respectively. Their original
archive SHA-256 values were checked locally against
7ba12557a5116c61e81761bbeed22bd14d9f90614ba1f924fd9cb476a375f7f1 and
ca98c431a06ae46c3ce0fdd9b020bc539868881c7895a64f21e6059d0f08b0c4.
Earlier sources and build objects are excluded from this bundle.

receipts/IU891UniformAudit.strict contains the 46 named declarations
and their transitive axiom reports, plus explicit signatures for all
three conclusions. evidence/axioms.tsv is the matching table. Only
propext, Classical.choice and Quot.sound occur. evidence/constant-uses.txt
records selected transitive constant dependencies for the three roots.
It excludes sorryAx, ordered_selection, realized_obstruction and both
small-test arms. SHA256SUMS covers every other member of this archive.
