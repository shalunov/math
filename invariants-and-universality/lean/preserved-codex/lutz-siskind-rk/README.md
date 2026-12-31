# Lutz–Siskind Questions 4 and 5 (Baire case)

## Question 4

Use `import RKApplications.Question4` and open
`InvariantsUniversality.InvariantChoice.LutzSiskind`.

Under the monograph's `FullHistoryNaturalAD`, take
`M := martin (actualConeGames_of_fullHistoryAD ad)` on the actual Turing
degree quotient. For every ultrafilter W on that same quotient,

* `question4_maps ad W F G` takes `M.map F = W` and `W.map G = M` and proves `W = M`.
* `question4 ad W` gives the equivalence between mutual reducibility
  and equality with M, quantifying the witnesses separately.

The printed definition in [InvariantChoice.tex, lines 51–54](https://github.com/shalunov/math/blob/cc47a8e7/invariants-and-universality/Source/InvariantChoice.tex#L51-L54)
uses maps on the quotient and all subsets. It requires no lift,
measurability restriction or inverse law for the two maps.
[The application, lines 276–279](https://github.com/shalunov/math/blob/cc47a8e7/invariants-and-universality/Source/InvariantChoice.tex#L276-L279)
is paper Question 4 and thesis Question 9.11. The proof applies
`ConeDichotomy.printed_cone_dichotomy_8_1_1` to F. Domination gives
`M.map F = M` directly. Stability rules out G by strict RK decrease.
Identity maps witness the converse.

This is the ordinary Lean interface from the monograph. The input
`FullHistoryNaturalAD` states determinacy of all payoff sets of plays
in natural numbers with full finite history. The file does not interpret
the result inside an arbitrary first-order model of ZF or prove
determinacy. See the expanded hypotheses and axiom reports in
`receipts/Question4.api.txt`.

## Question 5, Baire case

Use `import RKApplications.Baire` and the same namespace. The module
imports the original fused donor independently of Question 4.

* `translatedDraw_singleton_countable` pulls the countable fiber of an
  actual degree back through the injective map r ↦ a ⊕ r.
* `baireDegreeLaw_nonprincipal` uses `categoryImage_mem` and the
  impossibility of a countable residual subset of Cantor space.
  Each singleton is nowhere dense because one can flip a bit outside
  any finite set of fixed coordinates.
* `question5_baire ad a` proves that the category degree law with any
  fixed join parameter a is not RK reducible to Martin measure. If it
  were, its identity map would make it a common nonprincipal predecessor,
  contradicting `DisjointPredecessors.printed_disjoint_predecessors_8_5_5`.
* `baire_zero_mem` proves the computable-zero instance is precisely the
  ordinary category law. `question5_baire_raw` rules out any single
  degree map realizing that law on **every** set of degrees.

See [paper Question 5, thesis Question 9.13](https://github.com/shalunov/math/blob/cc47a8e7/invariants-and-universality/Source/InvariantChoice.tex#L96-L97).
This packet treats the Baire question only. It makes no claim on the
Lebesgue question or the invariant meagre set strengthening.

## Verification

With the direct Lean 4.35.0 binary on PATH and the exact compiled donor
and its dependencies on LEAN_PATH, run `./verify.sh Question4` and `./verify.sh Baire`.
The script compiles just the named application, checks its downstream
client with warnings as errors, checks every named axiom report against
the stock allowlist and calls `leanchecker --verbose` on the single
new module. The kernel check replays its declarations against imported
objects. It does not independently replay the book or Mathlib.

This packet omits compiled objects and all copied donor sources.
`receipts/Pins.txt` identifies the public refs. `receipts/Donors.tsv`
records the module, action, Git blob, public source path, SHA-256, byte
size and prerequisite names among the 19 newly compiled donors. The
seven reused modules have no enumerated prerequisites in the last
column because traversal stopped at verified compiled objects.
`receipts/Reused*.sha256` use paths relative to the retained upstream
project. `receipts/MathlibPin.sha256` and `receipts/Inputs.sha256`
use paths relative to its parent. `Smoke.lean` imports all 92 reused
roots. `receipts/DonorObjects.sha256` records the isolated output.

`DonorBuild.py` documents the bounded compilation that produced
`receipts/DonorRun.txt`. It is independent of the application check and
is unnecessary if the donor is already available. It expects all 19
unmodified public sources under `donors/<module>.lean`, existing
`objects/` and `logs/` directories and the warm dependencies plus
the absolute `objects/` path on LEAN_PATH. The runner verifies each
source before compiling. It has no network or Lake step.
