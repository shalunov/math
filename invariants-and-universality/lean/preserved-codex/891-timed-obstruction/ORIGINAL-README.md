# §8.9.1 · Ordered matching · RandomInCategory

This is a scoped precursor. The new results do not prove
IU891.Ordered.not_RandomInCategory or the entire numbered statement.
No prior source, proof or receipt is replaced. The manuscript mark is
inv:t:mixed in Source/InvariantChoice.tex, lines 1369–1378 and 1454–1504,
at shalunov/math 6fcbf322f7427c66d562949b1380a8b2cf5c36c9.

## Checked results

The full elaborated signatures are in receipts/IU891TimedAudit.strict.
The following declarations are in IU891.Timed.

* structureOf, zf and omega interpret the actual small-tests language
  on M.obj with M.mem and M.omega. The formula homomorphism and slot
  relabeling feed the retained ReverseZF Separation and Replacement proofs.
* timed_ad M proves the small-tests timed determinacy assertion from
  IU823FO.AD M. The response to a full opposing graph is computed by
  internal iteration. The entire response graph is constructed in M.
  Only the second player uses the current opposing move, and the two
  branches use the actual paired payoff. No standardness hypothesis occurs.
* graph_cantor, borel_iff, as_probability and fair_law put the graph
  reals, least Borel families, and a genuine §8.2.2 fair probability
  on the same carrier. The proofs compare both forms of internal arithmetic,
  disjoint additivity and increasing unions, using countable additivity
  through the proved disjoint differences theorem. cylinder_mass gives the
  exact dyadic cuts on each individual graph cylinder at all model lengths.
  No equality of entire native model records is used. The stronger
  IU892Transfer.Fair law for arbitrary listed level unions is not asserted.
* replay_child and replay_step preserve order. Each earlier coordinate
  applies the original vector with the original index and parameter tables
  or the actual class map. The last category quantifier remains inside the
  original wordLaw, as in the witness. For the chosen site the complete
  two-way pushed event law is retained. The witness already contains this
  statement, so no realization or reduction hypothesis was introduced.
* random_in_category_obstruction takes just native AD and the literal
  RandomInCategory witness. It fixes one target site, the original
  parameter and supplier, and a genuine probability schedule. For every
  internal exceptional set e avoided by the native tape law it gives
  a wordLaw-large set B and an internal set of accepted graph histories
  with the empty root. At accepted prefixes the missing children satisfy
  the actual category Step or the exact native fair avoidance condition,
  according to their original tags.
* At each accepted terminal row, eligible is an internal relation of
  §8.2.1 Borel selector codes with a nonempty fiber. A code determines
  its evaluator uniquely. The bank graph tests all internal indices of
  the representative enumeration. Each output is pulled back along
  z ↦ join u z, with fibers contained in a two-point set. All tests
  satisfy Thin at that row. bank_hits reads every translated real of the
  output degree on the coded dense intersection. For any table assigning
  an eligible code there, some index fails FirstGood for e. The proof
  constructs the countable sequence of exceptions internally and uses
  §8.9.2 meager_bound_seq with timed_ad and the actual Baire theorem.
* realized_obstruction also supplies an accepted terminal history by
  internal induction and an actual table eligible at each given row.
  The table may depend on the row. It is not a uniform selection.

## Open interfaces

The first gap in lifting the accepted histories to §8.9.2 is at a random
step. For the fairCoin graph μ and a subset b of bits M, one needs the
implication from IU881.Fair M (fun z => ¬ M.mem (encode z) b) to
IU.SmallTests.OuterNull μ b (bits M) M.omega. At the final step one also
needs IU.SmallTests.NullBorel μ e (bits M) M.omega to imply native fair
avoidance of e. The precise types are checked only as propositions in
receipts/coimport-client.strict. Neither implication is a premise of
the obstruction. The existing small_null statement has a different input.

The client also needs large-prefix selection of one eligible code table,
the resulting ManyThin judgments, and the internal choice and union of
the first-arm null bounds across all indices. The countable meager
exception proof above handles the category side only. In particular,
IU892Transfer.first_arm was co-imported and its type checked but was
not applied on an assumed ManyThin. No second-arm result enters the proofs.

## Source and evidence

* src contains 19 production files and one audit. Source order and the
  SHA-256 hashes of source, object, original compiler and named kernel
  receipts appear in evidence/source-order.tsv. The original compiler
  receipts in receipts/*.strict record Lean 4.35.0 with --trust=0 and
  -DwarningAsError=true. Every new source separately passed leanchecker -v
  as recorded in receipts/<module>.kernel.
* evidence/axioms.tsv lists the transitive axioms for all 167 named
  declarations, with the raw output in receipts/IU891TimedAudit.strict.
  The only axioms used are propext, Classical.choice and Quot.sound.
  evidence/constant-uses.txt records recursive constant-dependency
  membership for five roots, including the absence of sorryAx and of
  either first_arm or second_arm in those proof terms.
* evidence/module-order.tsv is the actual dependency order read from
  the module objects, coalescing repeated direct imports. Through the
  audit there are 3,845 modules including 2,379 stock modules, 925
  Mathlib package-set modules, 199 unchanged retained project providers,
  322 freshly checked public providers and 20 new modules. A further
  85 public modules are marked coimport-only for the independently
  checked compatibility with the published IU892BothArms.
* evidence/import-order.tsv pins all 606 project providers and
  Mathlib.ModelTheory.Definability by revision, path, Git blob and
  SHA-256 for source and local object. Repository paths for project
  providers refer to shalunov/math. All 407 fresh public providers have
  original strict receipts. The prior IU823Scope linter option is
  preserved in its row. It was not applied to new work. No prior sources
  or other branch archives are included.
* pins contains unchanged original project manifests and their marks.
  The Mathlib revision is 56a005855ea17e0b0958f73ec801ae140b0a1679.
  Each non-stock module has a Git blob in the order file. SHA256SUMS
  covers all archive members other than the checksum list itself.
