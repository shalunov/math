# Unordered support decomposition in membership models

**Status: conditional.** The new proof gives both full conclusions on the actual IU823FO carrier from three separate inputs. It does not prove the numbered result from internal AD. No assumption supplies a support, a degree enumeration, a block or an answer to the redraw question.

## Checked boundary

In `IU222Scope.lean` at line 60 the checked type of `IU222FO.support_of_inputs` is

```lean
∀ (M : IU823FO.Model),
  IU222FO.FairFacts M →
    IU222FO.FiniteSlices M →
      (∀ (I : M.obj), IU222FO.CountableIn M I → ¬IU222FO.FiniteIn M I →
        IU222FO.CaptureFor M I) →
        IU222FO.Unordered M ∧ IU222FO.Singleton M
```

Read `IU222Unordered.lean` for the full unabridged predicates Fixed, Partition, Decomposition and Unordered. Read `IU222Singleton.lean` for changed, Essential and Singleton. The arbitrary index objects, parameter arrays, family of maps, family of witnesses, their sizes and all measure tests use the same M. The maps are evaluated by the unique ordered-pair read operation with its empty default. All honest graph maps are admitted. The product event quantifies over all internal row graphs. The formulas `fair_formula`, `unordered_formula` and `singleton_formula` are interpreted by IU16410.Formula.holds on M.mem with parameters. No transitivity, external well-foundedness, standard omega or external restriction of a probability measure is used.

For finite I, `unordered_finite` and `essential_finite` discharge capture by taking the whole head. `unordered_empty` and `essential_empty` require none of the three inputs. K may be empty or internally countable. The proof uses a common typical sample for the entire family.

## What remains to be attached

The required antecedent is `IU823FO.AD M`. No Lean proof in this delta converts it to the following inputs.

1. **Probability on the internal arrays.** See `FairFacts` in IU222Rules and `Sections` in IU222Sections. For the precise cylinder-cover test in IU222Cost the four missing facts are non-nullity of the full product, countable intersection for internal definable families, the flip zero–one law, and both directions of Fubini on coded events for every split into retained rows and their complement. The cover definition assigns cost 2^(-n) to n distinct sites. A budget certificate allocates disjoint length-n binary prefixes inside a k-zero cylinder. The lengths, sites and certificates are model sets. The comparison with a normalized completed fair product, including the equivalence with ordinary dyadic small-cover budgets, is open. The endpoint's use of the word positive means failure of this null test. No completed probability graph is claimed.
2. **Finite slices.** See `FiniteSlices` in IU222Conditional, the fixed finite subset and moving-part implication of inv:t:slice on actual model degrees with the same singleton test. `slice_graph` and `frozen_delete` prove the application to the frozen unary map. `delete_row` requires just this inlet and Sections. No family of jointly measurable fixed parts is required.
3. **Infinite capture.** For internally countable infinite I, `CaptureFor` in IU222Rules asks only for typical finite capture of each entry in an arbitrary internal countable real list invariant under simultaneous rowwise finite changes. This is the capture portion of §2.2.1. Conditional containment and the requisite meet are proved in this delta for the finite degree outputs. There is no separate selection or enumeration assumption for those outputs.

At public snapshot ab59b0ffc07b0373b087c8bc06dc83f362799599, Recent-coverage.md blob bca41224ebf64fd2c63618da25f58e7a1c01b7e2 points §8.3.1 to the ambient fused degree edition. The §8.2.2 fair-law existence theorem in IU822FairExistence.lean blob bff3fedd920de24a7b3072660e2edf39918b5271 quantifies over a Mathlib language structure and its own internal AD and fairCoin. IU845ProductHull.lean blob 1770501c310ade4e8a6bafeab4cf1f77448fcef7 addresses covered relations on another language. Neither directly inhabits these IU823FO types. No nominal conversion is asserted. These files are outside the import graph.

## Proof guide

* IU222Deterministic, Index and List use the actual machine instructions, the least internal disagreement of evaluations, and the history code of a finite instruction table. Internal finite choice produces representatives for a single finite output. The resulting partial sequence has exactly the union of the whole classes as its range. Lower-cone and joined lower-cone versions are also checked.
* Rows and Flip give coded arrays, both split inverses and simultaneous rowwise finite modifications. Cost, Budget, Language and Redraw define and manipulate the internal null test. The binary intersection proof tags two disjoint prefix budgets. Countably many possible tapes in a fresh row are covered by the cylinders paid for by 0^(k+j)1. The null cover pulls back through any coded injection of row indices. The redraw uses I itself as a fresh row in the enlarged product, justified by foundation.
* Conditional and Sections code the complementary event and the unary map. Heads proves internal countability of all finite heads. Rules constructs the whole representative graph with the real-list invariance proof.
* Cap and Meet prove finiteness and typical inclusion of the conditional degree set from FairFacts. Intersect the output with the fixed conditional set and stabilize its size. One typical finite intersection exhausts that set, since adding any missing typical label would strictly increase the size. Reorder the private tail and the omitted singleton, use zero–one and intersect over this finite conditional set. This proves the needed meet. Prune removes noncomputing rows by first-order induction over an internal enumeration.
* Block defines a map on each degree subtuple, with empty fallback for any exceptional infinite raw value. Size proves that a minimum enumeration length gives an actual bijection. Family stabilizes sizes and the finite family itself. Unordered constructs the three coded simultaneous witnesses and proves exact support, disjointness and positivity. Singleton proves both directions of the independent replacement criterion.

## Source pins and verification

The source repository is shalunov/math. The print pin is 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, invariants-and-universality/Source/Least-Supports.tex lines 220–231 and 256–296, Git blob cc5914632bfe63be2cff27afa98e0d1dbfe70de7. InvariantChoice.tex at that pin has blob 2cc034353cd9a50c6549fd7924becdadce71f143, finite slices starting at line 262.

Public prerequisites use c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32. The unmodified preserved-codex/823/source-order.tsv is included as order.tsv, blob 9270c081e2de74ccde3efc75c7830d348cc6d91c. It pins 28 prerequisite modules with paths, Git blobs and SHA-256 digests. IU823Sem has blob cbe1f725be043e444e5f16257b3625948aee1e46 and IU823Scope has blob d718f06ac4e74089205811a2cdea504159936b17. The stock graph imports Lean. The requested Mathlib pin is 56a005855ea17e0b0958f73ec801ae140b0a1679, with lake-manifest.json SHA-256 6fcb8417bf0d6056cebf3c9f9bacd4569f21f3b9c571c60649150b9118b55147. No Mathlib module is imported. Stock Lean 4.35.0 commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc compiled the pinned public sources in their own order. Upstream IU823Scope has two existing unused-variable warnings at lines 16 and 17.

The new 22 proof modules comprise 115516 bytes. Source and object hashes, import edges and names are in reports/modules.tsv and reports/names.tsv. The 22 strict compiler checks and the separate 22 stock leanchecker replays cover only the new proof modules. Leanchecker uses the Lean kernel from each imported environment. The audit checks source origins for 292 public names and covers 377 kernel declarations including generated ones. All dependencies are within propext, Classical.choice and Quot.sound. reports/axioms.txt gives the actual checked telescopes and individual axiom reports for 204 theorems. Audit.lean is generated by audit.py and is outside the proof chain.

For independent verification, extract into a clean working directory with the pinned Lean on PATH. Check the original receipts before rerunning. In a fresh extraction run the following commands. The public build downloads only the pinned public prerequisite sources if absent. A supplied public directory with the pinned Lean sources and compiled objects may also be used directly, starting at verify.sh. The checks regenerate the same-named reports in the verification directory.

```sh
sha256sum -c SHA256SUMS
bash public-build.sh
bash verify.sh
bash checker.sh
bash axioms.sh
python3 inventory.py
```

This handoff contains the new sources, verification clients, receipts and public dependency metadata. It contains no prior ambient proof source, binaries or private dependencies.

All 28 pinned public modules were independently matched to the repository upon publication; no provider source was copied or compiled. The published checksum file includes the normal files retained here.
