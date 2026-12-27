# §8.11.3 · Images of Martin measure

This delta completes [inv:c:content, InvariantChoice.tex lines 1794–1811](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L1794-L1811), Git blob `2cc034353cd9a50c6549fd7924becdadce71f143`. The refresh of Recent-coverage.md on main returned blob `c86fefa51fca83a37ae70b99d186e51862034c49` and no §8.11.3 entry.

## What was checked

In `src/IU8113Whole.lean`, `IU8113.images_of_martin_8_11_3` (line 73) constructs the three internal laws and proves the cycle of four equivalences under RawAD. `IU8113.images_of_martin_all_events` (line 87) gives the extensional version. The expanded type is independently ascribed in `src/AuditWhole.lean`. Both quantify over an arbitrary IU823FO.Model and every internal graph mapping its degrees to degrees. Every model subset of degrees is tested. All indices, oracle programs, cut comparisons and test layers use this model's own arithmetic. The proof uses the following steps.

1. Reuse the original `images_of_martin_1_2`. For each graph value, `incidence_read` identifies the incidence relation from `cone_content_graph_ad` by injectivity of ordered pairs and uniqueness in the graph. `graph_unit_cut` uses one cut for Delta and eventual Content at every varying b. Its unit test is exactly meeting all positive closed complements of b-enumerable opens whose measures are b-computable.
2. `fair_to_prefix` counts distinct charged prefixes via packed payments. `prefix_to_fair` assigns disjoint payment strings to internal batches. `fair_iff_prefix` identifies both null tests. Apply internal continuous pieces of a characteristic function to extract closed positive subsets, then `unit_iff_images` identifies the unit outer cut with conullity of every cone image. `images_of_martin_1_2_3` keeps both graph and cut witnesses.
3. `positive_shift` gives the zero-one result for arbitrary internal degree events. A null cone image has one internal sequence of arbitrarily small open covers. Above the code for its uniform clopen and mass names this gives a Schnorr test against all of its members. This proves (4) implies (2).
4. For (3) implies (4), `random_above` works uniformly above one internal real. For each program and chunk, maximize a discretized closed-set bound for preimages of small opens and stabilize it as the cost decreases. Quantitative inner regularity then bounds pullbacks off the exceptional part. Sum the exceptional outputs into an open of mass at most one half. Before choosing b, code a table of small open covers for the pullbacks of all sufficiently small clopens, with summable row bounds. The aggregate uses one b-computed entry per row. Tables for finite initial selections and a geometric tail bound give a b-enumeration and b-computable mass, including dyadic ties. Choose a degree member x outside the exceptional open by (3). If x failed a Schnorr test, uniform mass approximation and first-stage search would split its layers into sufficiently small clopen pieces for every program. The aggregate then covers every real computing x in the degree, contradicting (3).
5. `graph_content_dichotomy` (line 101) records the resulting one/zero content dichotomy for F(b) on a single cone above any prescribed real j. This threshold can include a jump. It also includes the auxiliary tables. This direct argument suffices for the corollary. It makes no standalone §8.11.2 claim at the exact jump, and uses no transfer from ordinary Lean tapes or separate DC result.

## Inputs and custody

This is an incremental packet relative to the frozen original `01a2b494-a0a6-7343-86f1-31439f7bc990`, archive `IU8113-images-clauses-1-2-checked.tar.gz`, 136212 bytes, SHA-256 `3ba1069e94a827c682f7bdd1cd745a883cb3a64e1165d45aba1af8d9b425c3ac`. Keep its source and receipts intact. The only non-public input is its `src/IU8113Images.lean`, SHA-256 `162c1ab303766d1a5da2deb19723bdb01f845d4606b77055df28ad693cd0b6ae`. The existing object is `11272736fa5be7314bf370a70980fedc02601df6112bfbe6dd7978a14eb654a2`. No frozen proof was rebuilt or replayed.

`receipts/dependencies.tsv` lists every input by revision, path, Git blob, source and object SHA-256. Revisions other than the frozen identifier refer to shalunov/math. The two additional public manifests at revision `4a3920449e2f988044fcf66924b2bfef306c85f7`, under `invariants-and-universality/lean/preserved-codex/`, are

* `8111-cone-content/PORTABLE-SOURCE-ORDER.tsv`, blob `aa617e9a31dea42956286ec874d3a2813275f905`, through IU8111Families (`cd22a0c0c84fe3d6dc945b6c9183144f61834e49`). Of 66 modules, 23 matched the frozen sources and objects, leaving 43 additional public inputs.
* `821/receipt.tsv`, blob `d5c8ae7d5474bca312abec403dcd2e3ace570fe9`, for J821Thin through J821Residual inclusive, six additional inputs.

All 49 additional source files are named by immutable public pins. The original compilation logs for these inputs and the initial co-import are in `logs/`. The packet omits duplicate public source, the original private input and binary objects. Imported Lean declarations use exactly the three parent modules IU8113Images, IU8111Families and J821Residual, with one shared carrier.

## Checking the delta

The compiler is stock Linux Lean 4.35.0 commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc. The original Mathlib pin is 56a005855ea17e0b0958f73ec801ae140b0a1679. No Mathlib modules are imported. `receipts/new.tsv` is the module order and source/object manifest. The 14 theorem modules under `src/` are the required new proof sources. The other three Lean files are probes. The source directory never joins the frozen directory.

The original check ran from `next/` under the frozen workspace with its existing objects in `../obj`. In this layout `source setup` sets the paths. `prepare.py` and `regular.py` verified the additional pinned sources in `providers/` and built missing public objects in `obj/`. Coimport.lean was checked separately. `python3 verify.py receipts` then recorded the final check of the delta. The script requires the exact original parent objects and a new output directory. The preserved receipt directory must be kept intact.

* `strict.log` gives every source/object pair, flags and exit status. Trust zero, errors on warnings and both automatic implicit options disabled.
* `kernel.log` gives the separate stock Lean.Kernel.Environment.replay check with the three parents imported at trust zero. It replayed all 170 new constants and compared full ConstantInfo for all 142 explicitly named declarations. No target was present in the initial environment.
* `axioms.log` gives the independent import, expanded type check, definitions and every named declaration's axiom report. The exact union is propext, Classical.choice and Quot.sound.

The SHA256SUMS file binds all packet members other than itself. The packet is a source delta for the original authorized publisher. It contains no permission or instruction to access an unavailable copy of the frozen material.
