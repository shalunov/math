# Theorem 6.4.1 · internal arity proofs and remaining inputs

**Partial result.** The printed theorem remains open. The name `IU641.printed_CM203_arity_6_4_1` is undeclared. The definition `IU641.FO.CM203` records the requested conclusion. There is no proof of `∀ M : IU823FO.Model, IU823FO.AD M → IU641.FO.CM203 M` here.

[Statement and proof, lines 4–161](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/quotient-arity.tex#L4-L161) at commit `6fcbf322f7427c66d562949b1380a8b2cf5c36c9`, Git blob `33520b8b4d0f9249aa374f4815156cf46226d8aa`.

## Start here

The source in [IU641Residual](src/IU641Residual.lean) lists the outstanding predicates and the separate checked implications for X₁ and X₃. The [fresh import and axiom output](receipts/imported-strict.txt) contains every new theorem telescope and prints the central definitions. Names below are in `IU641.FO`.

All new proofs concern the actual membership graphs of arbitrary `IU823FO.Model` at [the public model source](https://github.com/shalunov/math/blob/c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32/invariants-and-universality/lean/preserved-codex/823/src/IU823Sem.lean). Natural numbers, strings, ordinal comparisons and games are those of M, including nonstandard lengths. The only six original modules imported by the new work are the pure membership modules through `IU641FOLabel`. All applications use the internal graph reader. The former transitive-set and external Mathlib proofs remain separate in the unchanged original archive.

## Checked statements by printed clause

* **Lines 4–19.** The original `coordinate_bijection` and `quotient_surjections` supply the natural X₃ coordinate map and two onto graphs from Q. `Full` requires a subset and an internal bijection. `FixedJ` quantifies over every full subset after fixing one graph on three-element sets. `order_witness` gives a graph on injective triples by forgetting order. Tuples are finite graphs on 1, 2 and 3, represented by their displayed ordered pairs. `no_lower` derives the absence of lower witness arities from the positive properties.
* **Lines 21–46 and 67–81.** `lift_reduction` constructs an internal continuous E₁ reduction from the lift and finite unmarked thinning data. `grid_baire`, `some_bound`, `impossible_bounds` and `next_cut` prove the local retained-row argument. In particular the last row of a least local bound keeps splitting inside every smaller square. `keeping_of_squares` takes the diagonal of finite separated centers, proves continuity, retention and both reduction directions, and transports the prescribed target range. Constructing the whole coherent family of finite centers remains open.
* **Lines 48–65 and 83–103.** `ListOf.transfer` bounds the changes between any two enumerations of a triple of classes. `align` synchronizes the compressed depth intervals, with the actual odd quotient member as label. Equal labels two steps apart determine the binary derivative. `pulse_descend` rules out nonzero shifts of the padded signal and recovers E₀ equality. `compressed_graph` uses this subcode and defaults elsewhere. It suffices for the printed witness and avoids internally identifying the entire quotient of all infinite words. `spell` produces a legal ternary word for every real. `Chart.schedule` builds a single internal sequence of bit positions. `fresh`, `stabilized`, `final_separate`, `record_label` and `record_retained` prove the limit records have exactly the required run labels with arbitrarily late witnesses. `x1_on_charts` fixes the unordered graph before any chart or subset. The stronger input reduction `x1_fusion` consumes only the finite squares and original continuous map.
* **Lines 105–132.** `located` selects the least nongenerically constant coordinate with no extra category hypothesis. `nonsmooth` excludes every internal real classifier on a supplied invariant comeager lift domain. `hkl_colors` gives the original range argument from an actual raw reduction. No absolute Borel transfer is claimed. A second route removes that transfer from the X₃ implication. `pair_base` decides all coordinate equalities on pairs of raw representatives by countable intersection and tests a pair of inequivalent first rows. `separated_row` applies the marked reader at zero to constant arrays. The resulting coordinate agrees exactly on E₀ pairs and all earlier coordinates are constant. `pair_range` takes the entire image of this reduction as an equipotent subrange of Q. `selector` fixes the least triple-distinct coordinate map with its default before the full subset is supplied.
* **Lines 134–161.** `zero_one` uses an actual internal block game to get dense open codes for every invariant event or its complement. `arm` codes the shared head by even channels and the independent second tail by odd channels. `binary_roster` derives a single escaped class and a single internal code sequence for all charts under AD. `trigger` identifies the chart tests. `Batches.finish` proves the finite-to-limit part of the marked reader, including triangular dependence and reflection. `least_split`, `mixed_pair` and `binary_image` prove full image and the exact omission. `unary_of_binary` uses the ordered test ignoring its second argument. `positive_from_batches` needs no Q witness.

## Exact missing joins

For the same M with `AD M`, the following inputs remain unproved. Their full definitions and those of the structures they use appear at the end of the fresh import output.

1. `LiftSource M` supplies a continuous lift on a domain containing the intersection of internal dense open grid tests for every internal bijection X₁ → B. Its external analogue does not provide this graph.
2. `SingleSource M` supplies the finite singleton-row prefixes for those tests.
3. `SquareSource M` supplies the separated E₁ squares for any continuous grid reduction. The local cut and limiting diagonal are checked separately. The global linked extension, finite simultaneous separation sweep and its internal recursion are still needed.
4. `BatchSource M` supplies the finite triangular batches on the actual paired-channel codes. A genuine `MarkedReader M` directly suffices for `x3_threshold`. The external public §6.3.4 algorithm is preserved. Its ordinary naturals cannot instantiate these internal indices.
5. `∃ J, FixedJ M (Q M) J` is the actual unordered Q witness, before any full subset is chosen.

No checked producer matching the §6.3.1, §6.3.2 or §6.4.2 joins was available to this work. The public §6.2.2 Cantor category components do not supply the missing triangular or E₁ square construction. No assumptions about private artifacts, intermediate forcing models or ambient determinacy enter the files. No X₂ assertion is made.

## Verification and source inventory

Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The new source closure uses Lean and the membership providers alone. `providers.tsv` records all 18 public model modules with paths and Git blobs plus the six original graph modules. `sources.tsv` gives byte lengths, Git blobs, SHA-256 and imports of all 39 new files in order. The embedded original archive includes its original manifests, source, verification scripts and receipts. Its SHA-256 is `149046ddc1af3b70e113e5171870aa788d0c3d59f3f83cd6582c101b3be9a3a5`. Its historical progress notes refer to that earlier state.

After extraction, run `python3 next/verify.py` at the archive root. It checks both inventories and reconciles every new file against its strict compiler command and separate named replay. The original compiler invocations used trust zero, one worker, both implicit options disabled and warnings as errors. The named kernel checks use `leanchecker -v` on the newly compiled modules. The import audit ran in a fresh Lean process. Of 257 theorem checks, four were axiom-free and 253 used subsets of propext, Classical.choice and Quot.sound. The local receipt batch rechecked the two new assembly modules as well. No old source was rebuilt or replayed in this resumption.

For an independent reproduction using an existing checked provider path, put that path in LEAN_PATH and run `bash next/recheck.sh`. This writes only to `next/checked`. The original scripts `record.sh` and `check.sh` describe the captured workspace commands and depend on its original environment. The proof source has no absolute-path dependency.

### Public release scope and custody

The ordinary archived 39 new modules and the six exact retained membership modules selected by `providers.tsv` are included; other old components are not loaded by this proof. The checked conditional X₁/X₃ implications are not the entire numbered theorem. The work leaves the five original named producers open. No protected arithmetic source was copied.

Original proof sources are unchanged. Execution-path elisions and corresponding original receipt SHA-256 values:

- `receipts/assembly-strict.txt=a5be1ace52e2d16a3a423139e5352dc158dde8fab12dafdd46ba25ed3cb185fb`
- `receipts/category-strict.txt=9a402ad67304934907d966b3bf83ed474cd9840290bc340f062d6d5b8d03d915`
- `receipts/imported-strict.txt=0e3f2ef12330313607e50afb52de8904b8b3f662602ba35cf350b025fe444ccc`
- `receipts/initial-strict.txt=5312f355d1ea3f78763269ff35ae436fdae4c3db9810355c60fc9af4a8320820`
- `receipts/local-strict.txt=49bc0b5852c415abd7c4388f8d3bf73c368888cf620110c6d7f8ca5bed9efe60`
- `receipts/paired-strict.txt=f78e4de0c0ccfdb279fa4864b4a9c2705a1ffc6306e6430718010ef378cc5ccb`
- `receipts/squares-strict.txt=6806ac7d87dcacfe5489d9df0495125160787d90e844eec09349b3576e3c4e01`
- `receipts/tests-strict.txt=aeee3dba15762284aa8e6244c492d0b74e9abacb9a323406ec2581479536e3c7`
- `receipts/triangular-strict.txt=65e1e6e52bd80b04206a6670f8fc615d3c406e8d0e450e6ea243480bc191adb4`
- `retained/receipts/fo-strict.txt=f79902b3e6ec3bc84ad286fe84da5420abd57193ba27eaee9cbf7678dac0c4a7`
- `retained/receipts/label-strict.txt=2632f523a3c07d88a3bfd157cad45864f6ab23ef8eb3544e1434c4d641641955`

