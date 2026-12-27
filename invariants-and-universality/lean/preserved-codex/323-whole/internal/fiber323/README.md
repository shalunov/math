# Corollary 3.2.3, internal arities on the classified copy

## Checked scope

Fiber323.fiber_sizes_3_2_3 in src/F323Exact.lean works in an arbitrary IU823FO.Model. It uses the actual CE321.Copy and CE321.Forward on one common copy for the whole mixed roster. The roster, arity assignment, ordered indices O, maps F, ordinary set answers and copy are model objects. Every arity is a model natural, including nonstandard lengths. The argument covers distinct coordinates within one tuple and permits coincidences across tuples. Unordered inputs are sets of rows. An answer outside the range has empty fiber.

For every member and answer, both the pullback and the restriction of the original map to the image have IU323.Printed. This gives a model bijection with some model finite ordinal, with the power set of the model omega, or with the model set of countably infinite sets of such reals. It also rules out a model bijection with omega. No external enumeration, absoluteness of cardinality or identification of the latter two sizes is used. The proof does not assert that all three alternatives are mutually exclusive.

Fiber323.sameCopy quantifies over this entire roster. Fiber323.from321 uses the literal CE321.Conclusion and keeps the forward, converse and finite rule assertions on the same copy. Fiber323.fromProjection uses CE321.common_copy and CE321.from_coherent on CE321.OrdinalProjection. Fiber323.fromOrdinalOwner exposes the remaining input to the published CE321.eqcanon_internal_of_ordinal_projection. Fiber323.levelGraphs gives both answer-to-fiber graphs for any model set of answers. Fiber323.formulaAll gives a membership formula for the full roster assertion with parameters.

## First outstanding dependency

No unconditional AD-to-copy theorem is claimed. The first needed upstream term is AD M → CE321.OrdinalProjection M. The public IU311Internal.internal_ordinal_3_1_1 returns IU311Internal.Ordinal311 M. Its family is on an ordinal with graph totality over its Inputs. The CE321 interface takes Well and Binary on a well-ordered set. Binding them requires actual internal reindexing, domain and tuple transport and a conversion of the Borel lift on Pads plus EqualShape into CE321.Copy on Tape with joint-shape preservation. This proof does not replace that separate producer, and makes no new independent ordinary ZFC claim. No sharp multiplicity result is included.

## Source and proof

The manuscript is shalunov/math at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, invariants-and-universality/Source/Canonical-Equivalences.tex, Git blob 1d028a0c2a0ed9245c28009f3adf898ee71ba9a0. See lines 14–28, 47–60, 193–257 and 287–311, label ce:thm:trichotomy. The two readings use countable families with Borel equality tests in ZFC and well-ordered arbitrary families in ZF+AD. The result here is the internal calculation on the classified copy. Coverage consulted at 27b75c50b23f008fcf8b1ded20fe73a5fc588121, lean/Recent-coverage.md under the same project, blob 22d7a708efec764de0224daf5b23568f3bbc1e3e. At that revision the separate IU311InternalOrdinalOwner.lean has blob 8765c6e84e589ade826993e71f0cad0d926dde40.

* F323Base, F323Sample, F323Trace and F323Upper compare internal notions of finiteness, count samples by definable finite induction, and separate unordered families by finite membership tests. Ordered tuples use tagged coordinates. Padding gives an injection into X. For a fixed union a single internal enumeration of the code pool gives an injection into C.
* F323Change and F323Lower preserve occupied witnesses. A fresh pool handles bottom collapse. In an infinite ambiguous cell the odd subsequence stays fixed and the even subsequence codes an arbitrary real. Equality of changed rows forces equality of their original indices, even after forgetting order.
* F323Bound, F323Canon and F323Cases extract the kernel and soundness from the actual mixed rule by CE321.System.convert and CE321.System.raw. With bottom separated, agreement forces a fixed union. With no infinite ambiguous cell there are finitely many ambiguous points E. For each relation the tuples are covered by the power set of n × E under a reconstruction map. The relation set itself is bounded by the power set of the product of two power sets of n. The finite union argument uses model separation without simultaneous choice of representatives.
* F323Image, F323Native and F323Exact evaluate the original mixed maps, reflect equality on the image, reconstruct the unique row preimages and assemble the result. The prior internal cardinal comparison and conversion to literal bijections come from IU323.

## Reproducibility and custody

Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The 58 reachable public modules are in public-order.tsv with immutable Git commit, path, blob, SHA-256 and direct imports. All paths are relative to shalunov/math. The 16 foundational imports are followed by 18 reachable modules of 323-model-relative and 24 of 321-internal-finite. IU323Nominal is outside this closure. The latter two source directories are pinned at 1c0e64a049f92c85189bf3eb685820ef40514e41. CE321-donors.tsv records the import order used for the CE321 sources.

The prior-323 directory contains the original local manifests, README, audit and receipts. Prior source rows in its SHA256SUMS refer to the immutable public 323-model-relative/src tree. The published README adds a publication note and the published checksum list reflects this and its own ordering. All 19 prior source blobs and the raw delta, order, audit and named logs match their public pins. pinned-receipts.tsv identifies the public versions of the earlier records and CE321 receipts. Prior model-relative objects were reused without replay. No separate ordinary package was accessed.

The new source is in src/ in modules.txt order. delta.tsv gives the 12 new modules, 53,182 bytes and 1,237 lines, their direct imports, source hashes and local object hashes. The archive omits compiled objects. With the public dependencies on LEAN_PATH and the new object directory first, each new module m was compiled from src/ with

```
lean -t 0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../objects/$m.olean $m.lean
```

Each logs/F323*.strict contains the captured final compiler output and exit status. The separate checks from the package root were

```
leanchecker -v $(cat modules.txt)
lean -t 0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Audit.lean
```

logs/new-kernel.log names only the 12 new modules. logs/new-audit.log contains the expanded types and 136 axiom queries. Of these, 135 use only propext, Classical.choice and Quot.sound, and one uses no axioms. Classical.choice belongs to the Lean metatheory. The archive root SHA256SUMS covers every other member.
