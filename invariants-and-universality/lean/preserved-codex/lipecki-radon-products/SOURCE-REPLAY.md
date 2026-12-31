# Radon probability products: Lipecki (2013)

The question following [Theorem 14.7, p. 53](https://www.impan.pl/shop/en/publication/transaction/download/product/88098) asks whether the factors are determined up to affine homeomorphism and order for norm or Banach weak product topologies. This package checks the Radon application in the unnumbered section `geo:q:products`, using the already formalized Proposition 13.A.3. It does not claim that the underlying compact spaces are homeomorphic in either of these topologies and adds no numbered result to the coverage count.

For arbitrary families of nonempty compact Hausdorff bases, the original affine homeomorphism induces a bijection of all nontrivial probability factors and coordinatewise affine homeomorphisms. Singletons are removed; no compactness in the chosen norm or Banach weak topology is required. The faithful continuous-dual realization uses the full continuous bidual for the Banach weak topology. The two hypotheses on extreme pairs from Proposition 13.A.3 are verified for the Radon simplices rather than assumed. The actual endpoint is `InvariantsUniversality.MeasureGeometry.Lipecki.lipecki_14_7` in `proof/Lipecki/Question.lean`. The concrete `norm_client` and `banach_weak_client` are in `proof/Public.lean`.

## Provenance and existing checks

Original source archive commit: `06af73e450086ae97ff3ebcbd0a28693d30d244e`; SHA-256: `e960ea2e77f4501507f99c73fcc5481512dbe0f68ab0515e893de0b03596ef88`. All 28 original archive manifest entries were matched. The original manifest is retained for provenance; its three producer-specific support files (README.md, check.sh and env.sh) are not required for proof replay and are superseded here by these instructions and `check_warm.sh`. All seven Lean source files and original evidence files are preserved byte-for-byte.

The original proof checks recorded successful direct compilation of all four new modules, three independent client invocations and four scoped named kernel replays. The seven named axiom checks in Statement.txt and the two concrete client checks in Public.txt use only propext, Classical.choice and Quot.sound. This is preservation of original checked source and receipts, not a claim of a new build or replay. Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc), Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The two exact donor sources and their checked object hashes are listed in evidence/DonorBlobs.txt, evidence/DonorSources.sha256 and evidence/DonorObjects.sha256; they are not duplicated.

## Warm-only verification

From this directory, set BOOK to the absolute path of the existing monograph directory, ML to the pinned Mathlib checkout, DONOR_DIR to the original checked object root containing both donor and new module objects, and LEAN_BIN to the matching Lean bin directory. Run:

```sh
BOOK=/absolute/path/to/invariants-and-universality ML=/absolute/path/to/mathlib DONOR_DIR=/absolute/path/to/checked/objects LEAN_BIN=/absolute/path/to/lean/bin bash check_warm.sh
```

This verifies already-present exact source/object/stock fingerprints. Missing inputs fail immediately; no build, fetch, setup or compilation occurs. Optional `--named` checks three clients using the existing objects and replays the four new modules by name, reproducing the recorded output. No earlier donor is compiled or replayed. No compiled binaries are distributed.
