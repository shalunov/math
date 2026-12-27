# Internal transfer results for §8.2.4

These files prove support results for the printed Corollary 8.2.4. Neither clause of the corollary is claimed as a theorem. The original target, Brief824.Corollary824, remains a definition of a proposition. The new theorem Brief824.internal_transfer is in src/Transfer824.lean. See receipts/Inspect824.log for both expanded types.

## Proven scope

All 22 new modules import the original Candidate module through their dependency chain. Its exact input is included as input/Candidate.lean. It uses IU16410.Sets, IU16410.Formula and the original first-order separation and replacement schemas. The ZF structure omits the choice and distinguished-cardinal specifications. The only external import beyond Lean's prelude is CohenModel.

* Rank824 and Ordinal824 use the given internal formula language, separation and replacement to construct a rank graph. Each node receives the union of the successors of its children's ranks. The graph is functional and its values are ordinals internally. The proof works without external well-foundedness.
* Inner824 uses a membership embedding with image closed under members. Both structures satisfy ZF. No standardness of their naturals or completeness of their reals is required. The image of the inner omega is the outer omega, and a rank graph in the inner model still ranks the corresponding outer relation.
* Finite824 through Code824 recover finite graphs, compare the exact pairing indices in the two models and transfer well-founded codes. Registers824 and Oracle824 reconstruct the full oracle history. Inner.tle_iff works for old real arguments in both directions.
* Address824, Pigeon824 and Bijection824 prove both existence and uniqueness for the two directions of the internal pairing. Circuit824, Evaluation824 and Semantics824 prove internal truth-set existence, uniqueness and absoluteness for the candidate's countable NOR graph convention.
* Readout824 and Function824 construct a unique internal function for the joint bit tests of a code. The outer function with an old code agrees on old arguments with the inner function read from that code. Encode824 codes an arbitrary relation on omega by a single real.
* Path824 establishes the internal equivalence of branchlessness and ranking for relations on a subset of omega. Projection824 interprets binary and integer labels internally. RealTree824 uses one real for the edges and a fixed decoding for both labels. Tree.same_real proves projection emptiness in both directions and returns an actual rank graph.

## Open obligations

1. Establish equivalence of the candidate's register-machine convention to an independent ordinary notion of oracle computation. Establish full translations to and from ordinary well-founded Borel codes including the joint code for inverse images of every basic cylinder. The current proofs give the semantics and absoluteness of the selected presentations.
2. Construct the internal projection graphs for counterexamples to the particular Borel cone inclusions. Show that they present those counterexamples in each model. Tree.same_real takes a numbered projection graph and supplies no such compiler.
3. Construct the intended L[p] inclusion in arbitrary ZF models and justify its inner theory. No L[p] construction is supplied. The Inner parameter only describes a membership inclusion.
4. Internally prove the ZFC intermediate theorem including the random-real argument and Borel determinacy, or establish an equivalent valid route. Complete the invariant-intersection, join, cone and principal-ideal arguments. None of these missing steps occurs as an axiom or as a carrier field.

## Inputs and replay

The source pin is 21b297b0a1a54ae3f0ae92c1385e09e73a115425 in https://github.com/shalunov/math. The book directory is invariants-and-universality. See Source/InvariantChoice.tex lines 205–255, Git blob 2cc034353cd9a50c6549fd7924becdadce71f143. The dependency lean/preserved-codex/16410-scoped/CohenModel.lean has Git blob cb3a1ef6538eeb0a4e4013d41cacaff9e6c59fd9. The source was unchanged in this work. The existing checked object is a frozen input. No kernel replay of the protected dependency was performed. The object and source digests are listed separately in receipts/manifest.json. This package excludes its object and source.

The toolchain is Lean 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc. The lock identifies Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The Lean files here do not import Mathlib. With the original book and existing dependency object available, run the following from this directory using the pinned toolchain and Python with assertions enabled.

    python3 verify824.py BOOK_DIR EXISTING_OBJ_DIR/CohenModel.olean input/Candidate.lean FRESH_OUTPUT_DIR

The check requires the recorded original CohenModel object digest. All new modules were compiled with -t0 -DwarningAsError=true and independently replayed in the named stock leanchecker. The original compiler, dependency and replay logs are in receipts. The checker validates all 213 named theorems against propext, Classical.choice and Quot.sound only. These are Lean metatheory axioms and introduce no internal choice principle. In the first analysis of Inspect824.log the parser rejected the universe suffix on standard axiom names. The included parser handles this syntax and was checked against the unchanged original log. No Lean source or checker output was changed to address that parsing issue.
