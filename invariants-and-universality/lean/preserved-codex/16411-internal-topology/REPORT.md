# §16.4.11 · Beyond metrizable hosts

**Both internal topology obligations are proved.** The remaining consistency dependencies are exactly the ones still open in the public §16.4.10 model development. The unconditional independence assertion of the [printed corollary](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3786-L3791) remains open.

## Theorems

The new [internal topology theorem](InternalTopology16411.lean) has this type, at every object universe.

```lean
theorem IU16411.internal_topology :
    (∀ M : IU16410.ZFCModel.{u}, IU16411.Factors M) ∧
    (∀ M : IU16410.ZFCModel.{u}, M.GCH → IU16411.Powers M)
```

The [joined result](Corollary16411.lean) is `IU16411.beyond_metrizable_hosts_16411`. Its first three conjuncts preserve the exact common discrete guest and central involution from §16.4.8 at p = 2, the negative implication at continuum = ℵ_(ω₁), and the positive GCH implication for all Hausdorff SIN guests, including the existence of a nonmetrizable universal host. The model conclusion uses the same ground and extension as §16.4.10. Neither the host nor the guests in `AllSINAtK` are required to be first countable.

The [original four-input specialization](InternalTopology16411.lean) is `IU16411.internal_comparison`. It supplies the topology arguments of the existing `beyond_metrizable_same_models` receiver and keeps `GCHPreparation`, `ForcingConstruction`, `MetricSources` and `NegativeSources` as explicit owner inputs. The [newer specialization](Transfer16411.lean) uses the actual published `Hull.prepare`, `forcing_of_realization`, `MetricInputs.toSources` and `negativeSources_of_central`. Its type is

```lean
open IU16410 IU16411
#check IU16411.model_transfer
-- (constructible : ConZFC → Consistent (fun V => V.GCH))
-- (realize : ExtensionRealization)
-- (metrics : ∀ V : ZFCModel.{0}, V.GCH → MetricInputs V)
-- (central : ∀ V : ZFCModel.{0}, CentralOmission V)
-- (h : ConZFC) :
-- (∃ E : CohenExtension.{0}, Contrast E ∧ AllSINAtK E.ground ∧ ¬ AllSINAtK E.extension) ∧
-- Independent AllSINAtK
```

**First outstanding input.** The [owner's exact theorem](https://github.com/shalunov/math/blob/71352c78ab42e428b256e842d20e8d7b39210fb0/invariants-and-universality/lean/preserved-codex/16410-model/src/FixedResult16410.lean#L27) assumes `ConZFC → Consistent (fun V => V.GCH)`. It also needs realization of the specified generic extension with relation names, internal metrization and isometric universality, and the model-internal central omission theorem. Its [scope](https://github.com/shalunov/math/blob/71352c78ab42e428b256e842d20e8d7b39210fb0/invariants-and-universality/lean/preserved-codex/16410-model/README.md) explicitly records these gaps. No transitive-model or external-subset assumption is used here.

## Proof construction

* [Scale](Scale16411.lean), [Relation](Relation16411.lean), [Quotient](Quotient16411.lean) and [Roster](Roster16411.lean) select conjugation-invariant open identity neighborhoods internally. Successive squares lie in the preceding neighborhood. Symmetrized differences give a sequence of bi-invariant entourages. Membership at every internal natural index is a congruence. Each class, group operation, and quotient projection is coded by an actual set of the model. The quotient codes are selected into one internal graph over a small identity basis.
* [Uniform](Uniform16411.lean), [Metric](Metric16411.lean) and [Density](Density16411.lean) prove continuity, separation, first countability and SIN for the quotient. Interiors of the entourage sections give the basic opens. A small family of centers selected from the original basis, crossed with internal ω, bounds the weight. The quotient identity neighborhood at index zero pulls back inside the prescribed open. The exact `Factors` proof needs no GCH or metric producer.
* [Pseudometric](Pseudometric16411.lean) pulls any actual internal bi-invariant metric back to the original group as a set of rational upper cuts. The proof checks the triangle inequality, invariance on both sides, open balls and the precise zero kernel. The explicit rational-distance refinement theorem uses the owner's metrization input. The owner represents metrizability in `Factors` by first countability. That theorem is proved independently of the distance witness.
* [Pointwise](Pointwise16411.lean), [Basis](Basis16411.lean), [Grid](Grid16411.lean) and [Product](Product16411.lean) construct the K-fold internal function group and the least basis containing the cylinders and closed under binary intersections. Induction over definable subfamilies handles nonstandard finite intersections. The GCH sequence bound controls the basis size. Constant functions give the lower weight bound. The initial topology and invariant-neighborhood proofs let the original internal diagonal embed every eligible guest.
* [Core](Core16411.lean) gives set, basis, and topology lemmas. In particular no closure under externally selected families is assumed. The original internal diagonal and old comparisons are imported without alteration.

## Evidence

* [Strict compiler](receipts/strict.log) binds each of the 16 new source and object pairs under Lean 4.35.0 with trust zero, one job, warnings as errors and both automatic implicit settings disabled.
* [Named kernel](receipts/named-kernel.log) records all 219 new declarations replayed together over the exact imports, with before-and-after equality of type and proof for all 82 named theorems. [Axioms](receipts/axioms.log) records the heads and axiom dependencies. Twenty use no axioms, and the rest use subsets of `propext`, `Classical.choice` and `Quot.sound`.
* [Module replay](receipts/replay.log) covers the new modules in both Lean checker modes. [Export checks](receipts/exports.log) include fresh Lean, Lean paranoid and independent Nanoda checks for the named topology and rational pseudometric results, and for the model-transfer theorem. The joined export was inspected for proof bodies and axioms. Its old product receiver was reused. A separate optional Lean4Lean probe could not read the 4.35.0 object header. Its CLI also interpreted the export filename as a module. No Lean4Lean pass is claimed.
* [Closure verification](receipts/closure.log) starts with the literal statement and proof at the original manuscript commit. The [ordered manifest](closure.tsv) binds 149 public modules at `71352c78ab42e428b256e842d20e8d7b39210fb0`, four necessary unchanged private receiver inputs supplied under `prior/`, 16 new modules, and two audit drivers. [Input hashes](receipts/inputs.log) bind the source and object digests used here and record the Lean and Lake pins, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The four prior files match the checked artifact with SHA-256 `53ed5313ca4b3befc9eaeb1699f1227f636f8dd1d8e106a51ed6445890a0405a`.

## Reproduction

The source distribution omits compiled objects and large exports. From the extracted directory, validate the archive and records with

```bash
sha256sum -c SHA256SUMS
python3 check-results.py
python3 check-closure.py "$REPO"
```

`REPO` denotes the root of a shalunov/math checkout containing both Git revisions. For a new machine lacking the checked imports, the optional bootstrap below uses a checkout at the later pin with the pinned Lean tools and Lake dependencies. It compiles the public and prior sources in manifest order. This bootstrap was syntax checked. The recorded run reused the checked receiver objects and compiled the additional public model sources in their original module order.

```bash
inputs=$(mktemp -d)/inputs
bash prepare.sh "$REPO" "$inputs"
export LEAN_PATH="$inputs/obj:$(cat "$inputs/path")"
```

With the exact imports on `LEAN_PATH` and the pinned toolchain on `PATH`, the following commands generate fresh records.

```bash
out=$(mktemp -d)
bash strict.sh "$out"
bash replay.sh "$out"
bash exports.sh "$out"
python3 check-closure.py "$REPO" > "$out/receipts/closure.log"
python3 check-results.py "$out/receipts"
```
