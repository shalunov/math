# §13.B.2 — internal second antichain rosters and ground codes

This is a scoped checkpoint. The manuscript is Geometry-of-Measure-Extensions.tex at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9. Lines 3417–3423 specify the order and commitments. Line 3434 uses countability of an antichain in the small extension and a ground real code for the enumeration. The fixed eventual dyadic assignments are inherited from the already checked first forcing.

## Checked statements

The namespace is IU13B2.Dyadic.StemCode. The entry point valid_stem_ground_code in src/StemSuccessor.lean takes only a stock for an arbitrary IU16410.ZFCModel.{0}. For a supplied edge name and coding data the more detailed successor_ground_rosters includes the rounded bank and containment of each valid stem. The codebook and decoder exist in the ground before the generic is chosen. The conclusion applies to each actual Generic (first V) G and each internal antichain for the evaluated edge relation on (refresh A g).Q. Stock existence and the actual name evaluation are in the frozen closure. Use receipts/Statements.log for every exact theorem header and definition, pins/declarations.tsv for file and line, and receipts/Imports.log for the frozen interface checks.

- StemMerge proves the two same-stem refinements by hand union with reflexive tape comparisons, hence the internal injective projection.
- StemTags applies both bounds of Term to every row. StemFinite codes a finite subset of the rounded bank by its bounded binary word of indices. All widths, finite sets, indices and words are internal. Neither unrestricted tags nor unrestricted finite hands are counted as a countable family.
- StemRoster produces the empty graph in the empty case or a map of the entire internal omega onto the antichain. Repetitions are allowed. StemProbes and StemDictionary separate distinct hands via finite prefix observations and distinguish the stem even for an empty hand.
- StemBits through StemDecoder encode the domain and all bits of the dictionary entries in one real. The ground decoder maps all reals to relations. Every valid encoded roster is recovered as the original graph.
- StemLift through StemGround verify the graph, formula, bit and membership transfer along emb g, apply no_new_real to the written extension real, recover the ground range and reflect the roster. GroundCopy records the same real, both whole graphs and exact range, for every given roster. The ground dictionary uses internal choice. No parameter-free or external Borel decoder is asserted.
- The next printed issue is obtaining a condition in the chosen first filter forcing the enumeration/maximality statement in the candidate. No such truth or decision principle is asserted. No reflection of antichain status to a ground order, predensity, analytic tree, absolute collapse, properness, iteration or numbered completion follows here. The earlier first-master and separate B1 proofs are outside the imports.

## Provenance

The compiler is Lean 4.35.0 with stock Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The extension starts with import DyaStages. Only the 15 new sources were strictly compiled and individually checked in this run. The 132 frozen providers stayed in their recorded order, with the original verified Dyadic objects ahead of any development objects. No frozen proof was rerun. All paths under src are new here.

- pins/inputs.json gives the repository, source, toolchain and frozen references. The public selector is the 132-row SOURCE-DELIVERY.tsv at 11687962002427eba393b5a2fcc6b0c7e17d8958, Git blob 906a66693a448d3ec4540a9f2fffc584aace32b0.
- pins/provider-order.tsv has no header. Fields are module, public revision or new, repository or local source path, Git blob, source SHA-256 and actual original object SHA-256. The first 132 rows were checked against the public selector and the frozen local bytes. The final 15 bind the strict and kernel receipts.
- pins/direct-imports.tsv lists each module followed by its direct import names. pins/mathlib-roots.tsv lists the imported Mathlib modules with source Git blob, source SHA-256 and object SHA-256. Stock Mathlib's transitive package manifest digest is in pins/inputs.json.
- pins/new-source.tsv gives module, byte count, SHA-256, Git blob and import. pins/new-order.txt is the new strict compilation order. pins/declarations.tsv gives module, line, kind and name.
- receipts/strict.log and receipts/kernel.log record individual commands and source/object hashes for the new modules. Each named leanchecker process replayed one module. receipts/Axioms.log records all 84 explicit declarations. The audit files are queries only. receipts/integrity.log binds the checks. SHA256SUMS covers every other file in this checkpoint.

The original local checkpoint omits compiled objects, dependencies already published and other proof runs. No archive or upload is part of this checkpoint.
