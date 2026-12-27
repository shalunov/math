# §8.6.2 · One-sided absorption

**Build gate passed. The whole theorem remains open.** This handoff contains 47 new Lean modules in src, 7,295 lines and 320,753 source bytes. The only new import root needed by a consumer is IU862Reduction. See source-order.tsv for a topological order, direct imports, file sizes, Git blobs and SHA-256 bindings for each source, object and check log.

## Scope of the checked result

The combined declaration is IU862.Native.Bridge.one_sided_absorption_scope at src/IU862Reduction.lean line 84. It quantifies over the supplied IU823FO.Model and its AD. It gives reverse strictness, the translated law clause and an equivalence with exclusion of a specific obstruction. The last equivalence is a reduction. No whole numbered credit is claimed.

The print is shalunov/math at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, invariants-and-universality/Source/InvariantChoice.tex, Git blob 2cc034353cd9a50c6549fd7924becdadce71f143, lines 839–879, inv:t:absorb. Projects takes source first. Thus Strict M X U Y V says V is strictly below U. The first factor of TensorLaw is the outer quantifier.

| Printed lines | Checked source and scope |
| --- | --- |
| 840–843 and 862–871 | IU862Represented.lean lines 16 and 22. A representing probability for W gives UniformSections and the binary equivalence. The existing absorption_iff_of_sections needs uniformity only in the strict-to-tensor direction. The opposite implication is already supplied by that receiver independently of representation. |
| 844 and 855–860 | The combined declaration uses the existing printed_reverse_strict_of_ad for every carrier and nonprincipal ultrafilter. |
| 845–846 and 873–878 | image_roster in IU862PushBank.lean at line 46 constructs the image laws from the internal graph of maps. IU862Strict.lean lines 35 and 45 use internal countable choice of real cylinder codes, probability uniqueness and the original iteration. The strict comparison, push by FullOutcomeGraph on every internal event and independence of the representing roster hold for individually represented rows. IU862Reduction.lean line 15 identifies the exact condition for an arbitrary bank of maps. |
| 847–852 and 878 | IU862Lebesgue.lean lines 14 and 32 prove the translated fair law is an ultrafilter and give the three equivalences for every parameter degree, including existence and uniqueness of the fair probability. All genuine choices of tensor and representing probability are covered. |

## First unproved obligation

Exclude PredecessorEscape M L under AD M, Ultra M (Deg M) L and Martin M L. See IU862Escape.lean lines 65, 71, 105 and 113. An instance would be a nonprincipal strict predecessor W with an internal witnessing graph f. On a cone the output fails to compute a fixed real and also fails to compute the input. For **every** candidate internal Borel probability there would be a positive closed K and a cone on which f avoids the entire degree image of K. The witnesses K and the cone may vary with the candidate probability.

The proved no_escape_iff identifies this obligation with existence of a Borel probability representing every strict predecessor. This is the use of inv:t:main at lines 862–863. The checked import DAG supplies the prescribed-law diagonal, which takes a probability as input. It does not produce this representation from strictness. The print obtains it through stability and recovery of a probability from commutation. The first stability step for a general non-dominating map would require the singleton random-slice result at lines 262–281. Neither that result nor the general representation implication is assumed here.

IU862CompactBound.lean line 80 gives the exact compact criterion on this carrier. The proof projects the product game's positive closed witnesses to a single row, proves the image is closed by an internal open-cover argument, and uses real choice on codes of open complements. Principal cases have Dirac representations in IU862PointMass.lean. IU862Reduction.lean line 41 proves an equivalence for the binary clause together with the countable clause **including existence of actual representing rows**. Necessity follows by repeating one witness. No necessity claim for a weaker formulation without the representing roster is made.

## Semantic bridge and independent product

- IU862BridgeBase, IU862BridgeNat, IU862NativeZF and IU862GameAD interpret the original §8.2.2 language on the same carrier and membership. IU862BitGraph proves inverse translations between native subsets of omega and binary function graphs. The arithmetic and recursion proofs use the model's natural numbers.
- IU862BorelBridge, IU862LawLift, IU862Prescribed and IU862Fair handle the least Borel families, rational cuts, countable sums and full sets in both presentations. The test precedes the quantifier over arbitrary Borel laws in prescribed_diagonal at line 47. The argument uses IU822Internal.printed_diagonal_evaluation_8_2_2_internal_with_fair_coin with its prescribed-law clause.
- IU862RecursiveReverse.lean line 428 proves native_turing_equivalence, including the passage between partial and total oracle computations. IU862SectionBridge and IU862Represented apply it to the original UniformSections.
- IU862LawCode identifies probabilities by all internal cylinder masses. IU862Choice uses IU821FO.real_choice on their real codes. No global representative selection is made. IU862CountableJoin uses the original finite iteration and §8.6.1 uniqueness on ActualDegreeFull. IU862Commute*, IU862Rectangle, IU862SwapCylinder and IU862ClopenTransfer prove commutation via clopen rectangles, swap, passage to outer measure and interleaving, with martin_asymmetric excluding the return reduction.
- IU862FairUnique constructs a single graph of the translated laws on degrees. IU862FairOrbit, IU862Inner and IU862Full give the zero-one argument. IU862PowerShift transports the probability by interleaving with a fixed parameter.

## Immutable ingress and checks

Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc. Mathlib pin 56a005855ea17e0b0958f73ec801ae140b0a1679. Public project shalunov/math at f99c01f8938a132a43e7a9442dfb7610dd11847d, relative to invariants-and-universality/lean. The two public roots are IU861NativePrinted and IU822FairWhole. The preserved IU862NativeRationalBorelProduct source has Git blob 50e2b4f69824599ca51a0f62e0e68d1d8f36cf49.

The public DAG in ingress/order.tsv has 249 modules. 33 original public objects were reused. Of these, 18 are bound by exact object pins and public source Git IDs, and 15 by locally read public Git blobs and object hashes. The remaining 216 public files and five missing Mathlib.ModelTheory objects were compiled serially once. The first Basic import stopped before writing its object because a cache directory shadowed Batteries.Tactic.Alias. The corrected search order is in ingress/effective-path. The initial diagnostic is retained in ingress/serial.log. The successful serial run took 381.1 seconds. Two inherited unused-variable warnings are in the public IU823Scope build log. No original proof was edited or subjected to a new kernel audit. The stock executable directory name reflects its prior use. No IU872 module occurs in the imported environment.

The local Mathlib directory is a source snapshot without Git metadata. The five ingress source blobs are checked individually against ingress/mathlib.tsv. The actual modules visible to the audit and their object hashes are in receipts/import-objects.tsv. This inventory records local paths for provenance, including external cache locations. The delivery is a native source delta with public dependency pins, not a relocatable compiler installation.

- gate/CheckImports.lean and gate/imports.log give the joint import and original heads. gate/bindings.tsv and receipts/bindings-after.tsv compare byte-for-byte across 254 rows.
- The 47 strict compile logs record lean -t0 -j1 -DautoImplicit=false -DwarningAsError=true. Separate kernel logs record leanchecker --verbose with one named new module at a time and exit zero. The scripts refuse accidental replay of a completed check.
- receipts/Audit.lean and receipts/audit.log give the literal combined type comparison, named heads, transitive axiom lists of 673 declarations, all 3,600 imported modules and the combined declaration's 10,133 reachable constants from 472 modules. Only propext, Classical.choice and Quot.sound occur. No ambient AD or model existence axiom is added.
- receipts/inventory.py and receipts/inventory.log record the post-check comparison. SHA256SUMS binds the original marker, sources, objects, ingress records and receipts. The 33 cached public objects are reached through symlinks whose targets are bound in the dependency records. The ephemeral compile lock and the manifest itself are excluded. For a read-only verification from this directory use `sha256sum --quiet -c SHA256SUMS`.

The handoff remains in the verified project directory. No Library copy or outbound publication was made.
