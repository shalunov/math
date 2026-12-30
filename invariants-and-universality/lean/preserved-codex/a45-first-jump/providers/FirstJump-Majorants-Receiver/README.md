# Majorants for the private EstimateReceiver

Use `import FirstJump.Majorants.ShiftedAdapter` and `open FirstJump.Majorants.Internal.L2`. The combined source commit is `ef2ad222029896b83d0cde3f0592f21f611ea3a7`. The adapter leaves the monograph, Coding, Majorants, Shifted and the integration sources unchanged.

## The checked Shifted input

Given `h : FirstJump.Internal.Shifted.Selection F E d f β C τ μ`, use the original `h.grid` in `FirstJump.EstimateReceiver.recover`. Both its type and its term work directly. The code plan stays unchanged. The exact elaboration appears in the second namespace of `Receiver.lean`. Its remaining hypotheses appear in `evidence/Receiver.txt`.

| Argument | Value |
| --- | --- |
| H | `grid (tables C) (chartRow d)` |
| D | `selected_event β C d` |
| grid | `h.grid` |
| L | `fun x => K (β x) (Names (C x))` |
| P | `fun x r => ConditionP (β x) (C x) (μ x) (τ x) r d` |
| t, y, choice | `μ`, `f`, `h.params.condition` |
| a, Y, l | `lo (lo d)`, `sample (hi d)`, `lo (hi d)` |

**The zero grid row is spare.** Test n of D corresponds to grid row `S n`. The shift concerns only the row being estimated. The receiver uses the very same vertex `v (plan H) x R` for all n.

* `selected_event` uses Shifted's actual `Raw` open simulation on every full seed. `selected_match` proves its identification with the open test on successful tapes, even outside the prescribed cylinder.
* `selected_fiber` identifies that event on `conditioned (hi d) s` with the Majorants seed event at `chartRow d (S n)`. `selected_on_prefix` proves the identification on every full seed having the prescribed prefix.
* `selected_target_grid h n x z R u` gives nested, definable clopen trials with union the exact conditional comparison target of the lead. For every j ≤ q, the finite j-trial probability is bounded by `(H (S n) w q i + 1) / 2^q` where w is the original coded vertex and i is Coding's actual slot at depth q of the pair formed by the transformed candidate and u. The one-unit allowance is from downward rounding.
* `selected_target_seed_cap` gives the conditional Thin conclusion from absence of a strict comparison on the limit. `selected_grid_budget` gives the printed-level mass inequality at every resolution, including depth zero.

The shift of a row index here is important for the subsequent quantitative argument. The theorem names `FirstJump.Internal.Shifted.iv` and `iv_graph` are included in the combined private proof export. The cofinal selection and grid are supplied by that provider. This package does not prove the separate cuts or the full recovery statement from the original degree criterion.

## General conversions

The grid argument of `FirstJump.EstimateReceiver.recover` is definitionally `FirstJump.Coding.Internal.Majorant H`. Put `H := grid G row`, with G assigning the selected model bracket tables. If `lev (row n) = n`, the original `grid_majorant` already has exactly that type. For a client whose row function itself assigns printed level n+1 at grid index n, use

```lean
grid_majorant_succ ad gdef cont r idx s
```

This alternative concerns a reindexed grid. The Shifted application above keeps the provider’s original plan. The actual hypotheses are printed in `evidence/Signatures.txt`. Here `idx : ∀ n, lev (row n) = S n`, `r : Inside row`, `gdef : Graph G`, `cont : Continuous G` and `s : ∀ x, Family E lev (b₀ x) (G x)`. The proof weakens only the root inequality. It applies the original theorem with a predecessor bound and leaves the grid, its row argument and Coding's plan unchanged. The stronger printed budget at every depth q, including zero, is `grid_printed_budget`.

The expression `(major_for_receiver ad e cap gdef cont r idx s).1` also works directly. Here `e : Inside lev` and `cap : OpenTrim E lev`. Its second component retains the original `major_open` conclusions on the selected family and the stronger grid estimate. `Receiver.lean` elaborates both expressions as named arguments of the lead's exact theorem. The output in `evidence/Receiver.txt` lists every remaining argument.

## Comparison event

For a row tape E encoding the free fair tail under a prescribed cylinder of length l, set `D := clipped E b₀ G row l`. Its receiver arguments are n, the selected path, the full seed, the candidate minimum and the open-test input. In that order the event is

```lean
Event E (b₀ x) (Chart.record (G x)) (row n) (join m u) (Exit.tail seed l)
```

Here `Event` inside the formula means `FirstJump.Majorants.Internal.Event`. The resulting D has type `FirstJump.ModelRecovery.Event M`. The definition also uses the tail off the prescribed cylinder. The selection producer must verify the `Rows` statement for its chosen D. No agreement of arbitrary off-cylinder extensions is presumed.

* `clippedD` proves formula definability for a definable base and chart assignment. `clipped_cap` gives the printed u-section bound.
* `target_branch` identifies the receiver target at Coding's `branch Y seed l` with the actual Majorants event. The coefficient is Coding's `leftTape R`. The candidate transform enters before testing attainment.
* `target_grid` exhibits a nested family of definable clopen seed trials with exactly that union. For every j ≤ q, each trial probability at j is at most (grid numerator + 1) / 2^q at the actual Coding index of the pair cylinder. The extra unit comes from downward rounding.
* `target_seed_cap` converts absence of a strict limit comparison at 1 / 2^k into the monograph's `Thin` bound on the conditional target.

These general lemmas separate the analytic grid conversion from the assumptions of the selection and estimate steps. The analytic closed family in `major_open` is distinct from the relation L on minimum names in `EstimateReceiver.recover`.

## Pins and replay

The lead's private tree is `original manuscript checkpoint` revision `f68453893a0deea8461057f60dc88191b40916a1`, directory `martin/first-successor/2026-12-30/lean/integration`. The source SHA-256 of `FirstJump/EstimateReceiver.lean` is `1b6563a0322b5066b2cad9a0ab015055388342e94832307cee9527848b43eb41`. Its rebuilt object SHA-256 is `4a1a218313a37d357abbd571350201c079f1e70293c4d5e1c3c98f486e67613d`. The combined lead object pins cover the 23 lead modules, 13 Minima modules, 16 Coding modules and 17 Scalar modules. The provider archive hashes match the lead's `model-archives.sha256`.

The Shifted checkpoint is `79e2d6d643cad5227542910f63c75c2e2d20e09f`, Library file the archived source package. Its archive SHA-256 is `7dd3e422e79ba09105d033a38fcc9ae759bd2b3dd4807a20f4230e36324d11c7`. The original archive of its Transfer dependency has SHA-256 `2107c4bad3fd02d179417201ad59383a11e80b8d5ded1135c6e4f022b9a621c6`. All 527 hashes in the Shifted closure matched during integration. Its 32 objects and the 27 Transfer objects are recorded separately in `evidence/ShiftedObjects.sha256`.

The Majorants checkpoint is `9f060cc05320708242a689d10506cb6c33024caf`, Library file the archived source package. Its archive SHA-256 is `58a4379895d0f9a1d0b0d28b63fcacfcf98c09ff7d6902d6f6e12a5bcb3fd71f`. The public A.4.3 tree is `shalunov/math` at `770747973d3b438194ff8a0ca5c55c2ee43d281f`. These model modules use the stock Lean 4.35.0 release without Mathlib.

Use the built, pinned inputs and the same release binaries on PATH. The integration tree must have its model receivers and three model providers compiled. The separate Majorants tree must have both the analytic core and its Coding adapter compiled. The replay stages exact dependencies into a fresh local build tree to handle the shared FirstJump namespace.

```bash
export FJ_INTEGRATION=/absolute/path/to/lean/integration
export FJ_MAJORANTS=/absolute/path/to/FirstJump-Majorants-Internal
export FJ_SHIFTED_BUILD=/absolute/path/to/FirstJump-Shifted-Internal/build
export FJ_RR_BUILD=/absolute/path/to/a43-relative-randomness/build
bash replay.sh
```

The script checks 23 lead sources, 69 lead and provider objects, 23 Majorants objects, 59 Shifted and Transfer objects and 449 public objects. It recompiles the three new modules and compares their object digests. It checks the receiver applications, prints all 23 theorem roots and their axioms, and runs named and fresh Lean kernel replay. The joint export includes the original `major_open`, `grid_majorant`, `EstimateReceiver.recover`, `iv` and `iv_graph`. The Lean kernel, Nanoda and Lean4Lean accept the export, with 6,959 declarations counted by Lean4Lean. Its only axioms are propext, Classical.choice and Quot.sound. `bash replay.sh quick` repeats every step except the full fresh-kernel replay.
