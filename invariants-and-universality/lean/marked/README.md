# Marked roster reductions | Invariants and Universality

This source group checks selected marked-roster, smooth-fibre and rank
results in Lean 4.35.0. See the [complete proof index](../Recent-coverage.md)
for the monograph’s other numbered results. These are local Lean checks,
not a Palomar submission.

## Checked scope

- **Nonmeager marked-head obstruction** and **sharpness over E₃ and EΠ**:
  `MarkedFinal.lean` verifies the nonreduction on every nonmeager Borel
  restriction of the literal head presentation, and the two graph
  counterexamples with exact E₀ degree on each nonempty whole fibre.
  Neither graph reduces to the corresponding base product with E₀.
  The module also checks the literal EΠ × E₀ absorption.
- **Positive smooth-fibre upper bounds**: `BookEThree.lean` proves the
  E₃ branch for hyperfinite coordinate equivalence relations;
  `EPiSmooth.lean` proves the full result over the literal EΠ base.
  The latter's endpoint is
  `InvariantsUniversality.EPiTrace.exists_reduction_to_epi_of_smooth_fibers`.
  Both use the actual compatible-anchor classifier in `BookLookup.lean`;
  smoothness on every entire compatible fibre is the hypothesis, not
  a supplied joint classifier. The nested-list compiler in
  `EPiToken.lean` accepts explicit successor lists and is a dependency,
  not a substitute for the `EPiSmooth` theorem.
- **Literal PCP* counterexample and rank-one comparison**:
  `MarkedRank.lean` imports `MarkedFinal` and proves the PCP*
  counterexample and EΠ strictly below equality of countable ranges.
- `RankCut.lean` checks auxiliary ordinal cut facts and the
  equivalence between uniform primeness and the Borel-target
  homogeneous-copy dichotomy. It does not formalize the full
  ordinal hierarchy or the monograph's general rank classification.

The checked book source is Edition VII at
[shalunov/math@1621996e](https://github.com/shalunov/math/tree/1621996e10de8a2503cd8b990e4a54b1fd83e6bc).
See `Source/marked-roster.tex` (mr:fresh, mr:kz-fibres, mr:kz-lookup,
mr:kz-smooth, mr:shani-pcpstar) and `Source/smooth-fiber-fixed-bases.tex`
(mr:kz-epi). The library includes the compatible-anchor applications of
[Miller's HKL proof](https://glimmeffros.github.io/unpublished/paristhree.pdf)
and [Dougherty–Jackson–Kechris, Theorem 7.1](https://doi.org/10.2307/2154620),
following the [Hjorth proof recorded by Tserunyan](https://www.math.mcgill.ca/atserunyan/Research_notes/Hjorth--embeddability_of_hyp_into_E_0.pdf).
The accepted Formalpedia Lusin–Novikov proof ports and adapted Tau Ceti
modules retain the exact Apache-2.0 licenses and upstream attribution
in `NOTICE-LusinNovikov.md`, `LICENSE`, `PORTING-TauCeti.md`, and
`LICENSE-TauCeti`.

## Replay

From the parent directory: `bash replay.sh marked`. The common
`lean-toolchain` and `lake-manifest.json` pin stock Lean 4.35.0
(compiler `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` plus inherited packages.
For an already built matching cache set `IU_MATHLIB_LEAN_PATH` to
its object search path, and put the matching Lean toolchain on PATH.
The replay follows `build-order.txt` in a fresh temporary directory.
`EPiSmooth` and `MarkedFinal` are separate terminal branches that
define some of the same EΠ interfaces; do not co-import them.
The endpoint axiom checks are in `Verify.lean` and `EPiSmooth.lean`.
No compiled artifacts or proof exports are included. From this
directory, verify the current source package with
`sha256sum -c CURRENT-SHA256SUMS`. The current manifest covers all 60
modules in `build-order.txt`, the separate marked-roster lookup source,
and the package documentation and licenses. It records source
identity, not a fresh compilation. The original `SHA256SUMS` is
preserved as the historical 50-module release record; its earlier
README and build-order digests do not describe this expanded package.
