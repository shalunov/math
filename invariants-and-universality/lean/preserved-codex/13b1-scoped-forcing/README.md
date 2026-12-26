# §13.B.1 · Scoped forcing and graph-test proofs

**Partial result. No numbered credit.** The checked endpoints concern one application of the forcing at a supplied ground. The relative consistency theorem remains open. There is no assumption of (BT), large-cardinal preservation, determinacy, or a model realizing the desired conclusion in the new proofs.

## Print

The original is [Geometry-of-Measure-Extensions.tex, lines 3393–3491](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L3393-L3491), Git blob `da972ca469bce352e9ab5ee6363e88fdb1e833f6`. Theorem `geo:t:positiveborel` is at lines 3403–3405. The target is relative consistency from ZFC with a Woodin cardinal and a measurable above it. In one resulting ZFC model, for each of Cantor space and the real line, every set of pairs with Borel vertical sections and Borel traces along every continuous graph must be Borel. The same model is to satisfy the two consequences for probability kernels and for total maps with Borel coincidence sets. These quantifiers must range over the model's own objects, including arbitrary sets of pairs.

## Entry points

All new names below are under `IU13B`. Importing `IU13BNames` brings in all 18 new modules. There is no hidden local import. See [the crosswalk](CROSSWALK.md) for the individual proof obligations.

* `First.Ground.assignment_order_preserves` constructs the internal first order, its fixed starting graph and ground-sequence closure. It proves preservation of all subsets of ω for the public hereditary-name valuation and supplied generic filters.
* `Internal.one_step` gives the projection to that first order, no new reals at the first step, and one stream parameter for the triple filter, assigned values, closed pieces, and the Cantor and real-line graph traces. The trace conclusions concern Borel witnesses in the ambient space whose restrictions to old inputs are prescribed. They do not assert (BT).
* `Internal.first_master` constructs the first generic and its countable union over a supplied countable ground. Every stronger external assignment admits exactly the same ground conditions.
* `Predensity.failure_analytic` and `Predensity.failure_iff` identify the analytic bad-family test for the second order. The latter uses an enumeration with the same initial assignment on each entry. This is the stage after labels at every listed commitment have been fixed.
* `Internal.stage_reading` simultaneously produces a Borel membership and genericity test for each condition and a Borel digit reader for every ground name of this one countable poset. Its soundness is on streams of generics over this same ground. For arbitrary names the reader takes the intersection with ω.
* `Khezeli.counterexample_transfer` is a local reduction for both consequences. It uses arbitrary eventwise measurable families of Borel probability measures and all Borel coincidence tests.

## Exact model boundary

The ground here is a transitive `ZFSet.{0}` with external standard natural numbers. The first order uses real codes as sets of von Neumann naturals, Kuratowski graphs and enumeration graphs in the ground. `ModelsGround` is the public twelve-sentence fragment. `First.Ground.ModelsPoset`, `ModelsSeparation`, `ModelsRead` and `Internal.ModelsCuts` are additional finite lists of closed membership-language sentences, interpreted via `Formula.Realize`. The ground must also have the explicit `SequenceFragment` (ω, flattening, choice of enumerations, dependent choice on internal serial relations), and the initial endpoint graph must have a ground enumeration. The code does not derive these hypotheses from a formal theory of arbitrary models.

**First unproved local interface.** For the same ground and first order produced above, construct an absolute numbering `e : Stem ↪ ℕ` by finite clopen tables, prove its interpretation agrees in candidates and their extensions, and derive both
```
Internal.carrier e (Internal.stock A B U V) ∈ M
Internal.order   e (Internal.stock A B U V) ∈ M
```
from the ground theory. These are exactly the two set-membership inputs `hc` and `ho` of `Internal.poset`. The carrier and order themselves are defined sets. The proof establishes the equivalence of the coded order with the actual extension relation and derives the dense-set tests by Separation. The next requirement is the forcing equivalence of this presentation with the true two-step iteration, including decisions of names for finite stems and finite sets. A supplied numbering and externally Borel isomorphisms of code spaces do not establish the requisite absoluteness.

**First unproved consistency interface.** Construct the forcing interpretation in arbitrary models of the actual starting theory or a syntactic relative-consistency argument. No transitive set model is extracted from syntactic consistency here. The external countability in `generic_through` and `stage_reading` is used solely for the candidate argument. It gives no uncountable agreement theorem in the containing universe.

## Reproduction

Use the official Lean 4.35.0 toolchain, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and a provisioned stock Mathlib checkout at `56a005855ea17e0b0958f73ec801ae140b0a1679` with its pinned packages. `mathlib-manifest.json` records the original package revisions. `stock-roots` lists the direct Mathlib imports. The receipts were made using the stock cached oleans for those imports, with the original manifest restored. The toolchain and Mathlib are external prerequisites.

Run the following in a fresh extraction with that stock environment already active. With a separate Mathlib checkout, set the stock paths first, for example by running `lake env printenv LEAN_PATH` in that checkout and exporting the resulting absolute paths in the shell used for verification.

```sh
sha256sum -c MANIFEST.sha256
bash verify.sh
```

The script requires an unused `check` output directory and a stock-only `LEAN_PATH`. It verifies `deps/` against the Git blob IDs in `public-pins.txt`. The original public files are present, so normal verification uses no network. It compiles `providers` in order, then `modules` in order. The proof sources contain no custom axioms, admitted proofs or native decision oracles. No generated olean is distributed.

The logs are from trust level zero with one compiler job, strict implicit settings, and warnings as errors. `leanchecker -v` replays each named new module separately. `Audit.lean` prints the axioms of 213 named theorems and three expanded endpoint types. `audit.py` verifies name coverage and the axiom allowlist. Separately, `KernelCheck.lean` reads the audited roots, follows their constant dependencies, rejects unsafe or partial dependencies and other axioms, and sends the closure to Lean's stock `Kernel.Environment.replay` from `mkEmptyEnvironment` at trust zero. It checks the returned type of each root. This tool is never imported in a proof. See `logs/kernel.log` for the replay of 25,017 declarations and `logs/axioms.log` for all individual results. Scope of the empty-kernel check is the named theorem closure. It excludes unrelated imported library declarations.

No public repository, index, claim roster or release was changed.

### Public-source release

The 13 exact public ground-forcing provider sources are identified in `public-pins.txt`; they are not duplicated. The unchanged `provision.py` retrieves only those public immutable sources and validates their Git blobs before `verify.sh`. All original new Lean sources, strict/named kernel checks, and first-stage scope qualification are preserved. This release does not construct the full iteration or prove the relative-consistency theorem.
