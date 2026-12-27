# Relative levels, least descriptions and selectors

This checkpoint concerns the bounded carrier needed for §13.B.3 in Geometry-of-Measure-Extensions.tex, lines 3537–3573, at shalunov/math revision 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, TeX blob da972ca469bce352e9ab5ee6363e88fdb1e833f6.

## Scope and calls

All three unbundled calls live in IU.CardinalFoundation.Relative.LevelObservation and use the supplied LevelObservation for the actual hierarchy, inaccessible κ, goodness for every subset of κ.ord.toZFSet, A bounded by γ.toZFSet and γ < κ.ord. The carrier X is level A κ.ord and the language uses structureOn A X.

1. IUActualRelativeLevelGraph.lean exports levelGraph at line 73. The uniform formula on [y,x] binds an ordinal domain and reads [domain,x,y] from the retained bounded histories. Internal.World.firstStage and stageSymbols instantiate the original consumers.
2. IUActualRelativeSyntaxNumbers.lean walks the natural grid by diagonals and evaluates finite insertions from earlier rows. A finite computation in X verifies an enumeration value. The least index gives a unique number to the pair of arity and the original syntax code. Internal.World.syntaxNumber is at line 318.
3. IUActualRelativeLeastDescriptions.lean uses acceptance, tuple graphs and truth from InternalDef. The priority is first the natural number, then the lexicographic parameter tuple. Internal.World.best_exists and newOrder at lines 287 and 296 provide unique least descriptions and well-ordering of any such block. The comparison depends only on the earlier relation restricted to the parameter domain.
4. IUActualRelativeOrderCuts.lean uses one supported relation on a bounded stage as a certificate for all the earlier comparisons by restriction. The first-order test checks the successive blocks of the actual hierarchy using the level formula. Internal.World.governedOrder at line 43 proves the external order property by first appearance, and certificate_iff at line 138 identifies exactly the accepted relations.
5. IUActualRelativeCoherentOrder.lean builds the actual relation in X by Separation on a product at successors, and Replacement and union at limits. The proofs give unique_cut, orderEntries, restriction, comparison_iff and joint_certificate. Internal.comparisonFormula on [x,y] quantifies over bounded certificates. Internal.World.precedes_wellOrder proves its well-foundedness and trichotomy. The unbundled definableOrder and selectorsWithStages calls at lines 320 and 323 return the original DefinableOrder and a selector with Bank.StageSymbols on the identical carrier.

Only bounded histories are collected in X. The comparison on X is a formula. This checkpoint makes no assertion about the global forcing interpretation, the all-set-sharp hypothesis, or the full printed theorem.

## Provenance and checks

Use evidence/ordered.tsv in order. The first eight source and object identities were checked before use and after the proofs. The direct donor is the retained IUActualRelativeBoundedHistory with checkpoint 0eca7f09b3525d56871326addaf654748c0c4d5ab867cec42cbf67b7b8814d83. The five new modules form a chain, each importing only the preceding module. Paths are relative to this directory. evidence/providers.json records the retained providers before this work. The schema provider is identified by owner-supplied revision and immutable Git blob because its repository-relative path was absent from the retained pin. No network fetch was used.

Lean 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Strict compiler and native compilation, one named leanchecker replay per new module, then import-only expanded endpoint and named axiom audits. The first audit driver used an unavailable formatting option. After removing that option only the audit was repeated, with the same adapter object and kernel receipt. evidence/receipts.tsv binds the five successful sets of checks. Raw receipts, audit inputs and one-line-per-declaration axiom tables are in evidence. All 133 named declarations were checked. Their combined axiom set is propext, Classical.choice and Quot.sound. verify.sh records the final check procedure. validate.py and index.py verify the raw records and generate tables. Empty development diagnostics are outside the checkpoint.

The files in src are ordinary UTF-8 Lean sources. SHA256SUMS covers the source, evidence, scripts and retained local outputs including binary hashes. Keep binary outputs local. There is no additional Library or publication action in this checkpoint.
