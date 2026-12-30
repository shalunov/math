# Internal shifted selection for the first-jump proof

Private source checkpoint for integration and review. This is the model proof of the common-minimum, fair-adjoining, shifted-presentation, Condition P and selection steps, including the tape interface for weak majorants. It ends at the selected family and Coding interface. The probability estimates, outer attainment and final recovery are separate tasks. The ordinary Borel statement is in the separate concrete Shifted package.

## Entry point

```lean
import FirstJump.Internal.Shifted
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal FirstJump.Internal.Shifted
open FirstJump.Minima.Internal (At CommonTest)

#check @FirstJump.Internal.Shifted.iv
#check @FirstJump.Internal.Shifted.iv_graph
```

The checked signatures are in `receipts/Signatures.txt`. For any universe and any `M : IU823FO.Model.{u}`, the degree-map entry point is

```lean
theorem iv (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (u : OnCone (Minima.Internal.At F TLe))
    (c : Minima.Internal.Cofinal (Minima.Internal.At F Minima.Internal.CommonTest)) :
    ∃ E d v β C τ μ, Selection F E d v β C τ μ
```

The graph entry point `iv_graph` takes `H : M.obj`, `MapsDegrees M H`, and the same two hypotheses with `F := pull M H`. Its proof uses the monograph's `pull_degree`. All numbers, programs, words, tapes, strategies, graph codes and quantifiers in the construction use the arbitrary model. The only degree-map requirements are internal graph membership, degree-valued outputs and ordinary invariance. Both hypotheses about the values use the Minima provider's `At`, which binds a representative at the given input. `iv_raises` proves strict growth on a cone. The transfer theorem produces actual open inclusions, so a putative fixed degree would cover its own random by a test. The argument uses the cone theorem on the definable, invariant set of nonfixed degrees.

## Receiving the result

* `h.params.selected` gives the internal strategy, field, prefix continuity, the lower reduction at every input, and degree equality on a cone. The selected function is called `v` here. Coding's vertex function is separately qualified as `FirstJump.Coding.Internal.v`.
* `h.params.bases`, `charts`, `shifts`, and `minima` are actual model fields for the decoded parameters. `h.params.decode x` identifies the presentation, family and minimum. The decoded data are unique. `h.params.condition x` binds the output representative inside that assertion. The construction never chooses a real-valued global lift.
* `h.params.closed` gives a prefix neighborhood avoiding the graph at any point outside the projected class. `h.params.random x` gives randomness of the minimum relative to x at every input. `Client.lean` checks the resulting randomness relative to `join x R` simultaneously for every R once x is above the coding threshold.
* The common program-and-cylinder parameter d has first component `lo d`, the pair of programs, and second component `hi d`, the cylinder word. Its test indices are `lo (lo d)` and `hi (lo d)`. `conditioned (hi d) s` puts the prescribed cylinder before the free fair tail s. `h.fair x` gives a single exceptional open set and uniform strict margin below one hundredth for all finite approximations of its fair-tail measure. `conditioned_count` proves the exact count identity.
* `h.events` codes the open simulation by the actual Majorants tape of marked rectangles. `h.events.trim` gives `Majorants.Internal.OpenTrim E lev`. `h.matches` identifies the event at `chartRow d (S n)` on every successful tape with membership in test level n. The manuscript numbers this level n + 1. Its budget is the reciprocal of two to the power `S n`. Row zero repeats the first simulation and uses the weaker unit bound. `lev_chartRow` holds also at zero.
* `h.family` and `h.analytic` give the Majorants provider's `Family` and `Conclusion` at every input. `h.chart` identifies the recovered brackets with the same strict coordinate record. `h.internal` and `h.continuous` are the exact graph and continuity statements required by `Majorants.Internal.L2.grid_majorant`. `h.grid`, `h.clock` and `h.degree` are the original Coding interfaces. The grid is `Majorants.Internal.L2.grid (tables C) (chartRow d)`.

## Proof and representation choices

`fixed_parameter` applies A.4.3's `slice_selection` and `recovery` to the slice `join b`. Its fixed record is transported to the random tapes by positive closed recurrence and degree invariance. `finite_lower` and `finite_upper` count interleaved bit pairs in both orders. `fubini`, `ae_swap`, `fixed_adjoining` and `fair_adjoining` use this count and the internal AD regularity theorem. There is no use of fair adjoining at an exceptional prescribed tape.

`closed_names`, `effective_projection`, `simultaneous` and `common` prove the effective projection and single-minimum assertion, using internal Minima for least points and adjoining a random tape. The same minimum works across regular presentations outside one null set. `joined_shift` compares outputs joined with the other presentation tape. `condition_p` uses countability and the internal closed-gap argument. `select_degree` uses DC to extract a cofinal index and AD for the bit game.

This internal proof uses A.4.3's signed affine dyadic chart and its separated base-four path with digits 0 and 3 in place of the manuscript's binary-value rational comparison chart. `valid_read`, `reads_shift`, `decode_continuous` and `brackets_recovered` prove the required reading, degree and continuity properties directly for this representation. There is no identification of the two literal name encodings. Ties are allowed in the projected closed class.

The trimmed simulation checks a finite initial stage and strict evidence for every comparison in the corresponding prefix. It stops admitting stages once the growing proposed union exceeds the cap. This can discard extra proposals on overflowing or nonregular tapes compared with skipping individual over-budget proposals. The global cap and openness hold on all tapes. `raw_exact` and `Selection.matches` prove equality with the whole untrimmed open set on each successful tape. The theorem uses the resulting open event in the fixed-point construction.

## Provenance and replay

The exact manuscript and adjacent audit were read at `original manuscript checkpoint`, revision `0ab11dc04a6ae2c4e722aa258edc30776b540ee8`, under `martin/first-successor/2026-12-30`. The SHA-256 digests are `f2e2992ad7eb83af74da45774fd253f76a45e0f5ab54f626a781ac500a6c757e` for `first-jump.tex` and `41fcbbca2f1b36231acd20e3b8f9902453af455b5bc75f2516c291e2714385ac` for `first-jump-audit.md`. The scope follows lines 243–370 and 435–468 and supplies the open rows from lines 371–390. No manuscript copies are embedded.

Use Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The public A.4.3 source is from `shalunov/math` at `770747973d3b438194ff8a0ca5c55c2ee43d281f`. Its stock reconstruction uses `8460a860bba650934c176d30c69b5152e1217967`. The model branch needs no Mathlib imports. The corresponding concrete project uses Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

Place the four original private archives under `../incoming` using the names and exact byte hashes from `receipts/Dependencies.sha256`. Their local commits are

| Provider | Commit |
|---|---|
| Minima | `4136158b4d9eab6b3b661684338de09d29042c52` |
| Transfer | `616e8ec167fd184c76691c0762ec6a9f56445eb5` |
| Majorants | `9f060cc05320708242a689d10506cb6c33024caf` |
| Coding | `108b0083e48db13a449b75446bc6b75b9d734004` |

From the extracted source root run `bash replay.sh`. This verifies the source manifest, reconstructs or reuses the public monograph, builds the pinned dependencies and Shifted with warnings as errors, checks the receiving client, and replays all 95 named roots. Use `bash prepare.sh`, `bash build.sh` and `bash verify.sh signatures` individually for a faster integration check. Public material is kept in sibling directories `../a43` and `../deps`. A clean setup needs Git, curl, Python 3, GNU make, GNU tar and zstd. The verification tools are from the pinned Lean release.

`check_imports.py` compares the full explicit import closure with 416 official A.4.3 object digests and 79 private provider object digests. The 32 local modules have their own `receipts/Objects.sha256`. The public and provider sources remain unchanged. `receipts/Named.txt` records replay by module name, `receipts/Fresh.txt` records the stock empty-kernel replay, and `receipts/Independent.txt` records Lean's export checker, Nanoda and Lean4Lean. The NDJSON export is rebuilt from `targets`. Its SHA-256 is in `receipts/Terms.sha256`. `receipts/Roots.tsv` lists theorem names and expression IDs and the three stock axioms. `receipts/Client.txt` contains the checked receiving signatures.
