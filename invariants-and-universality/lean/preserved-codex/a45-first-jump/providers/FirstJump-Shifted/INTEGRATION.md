# Integration notes

Use `import FirstJump.Shifted.FromTransfer` and `open FirstJump.Shifted`. In the ordinary branch use `iv_ad`. For a specified lift use `iv_degree_borel`, or `iv_borel` for a function of tapes. The cofinal hypothesis in all three cases uses the single target in `Criterion`. The program levels of `Rows` start at zero, and `indexAt` converts from one-based positive levels.

## Estimates

The private Estimates archive was checked at SHA-256 `faed8263c189c3c5af2b427a728e25d5be0d384ae464cde3798a0a3580419936`, including its source manifest. Its consumer is downstream. The following application describes the arguments by inspection of `FirstJump/Estimates.lean`. That application has not been checked here against a locally built Estimates project.

Given the existential witnesses `F, a, j, C, y, q`, the analytic result `h : Analytic F q j C` supplies `⟨s,good⟩` via `h.schedule`. The intended application using this exact schedule is

```lean
FirstJump.Estimates.selected_estimates
  cylinder conditionCell height run cell_nonzero cylinder_open run_open
  F (indexAt j C) (height_indexAt j C) (into (F:=F) q)
  q.continuous_into good
```

The selection into the subtype `F.L` is `into (F:=F) q`. The stepped simulation uses `Option (Option Word)`. Outer `none` blocks the history and `some none` contributes the empty open set. At good tapes `good_event` gives equality of the clipped event with the raw second row, and `good_containment` transfers the null-difference estimate. For the conditional probability use `B_eq`. The resulting field evaluates at a pair of tapes as `selectedB y j C n (v,w)`. No evaluation of an almost-everywhere inequality at a prescribed diagonal point is warranted.

The standalone receipt uses its own narrowed umbrella imports. Estimates supplies another valid way to narrow the three upstream umbrella imports. A combined source build should use just one such dependency tree and compile the clients there. To compile the Shifted sources under an already prepared combined `LEAN_PATH`, use the module order in `build.sh`, directing the objects to that combined root. The provider object digests in this checkpoint apply to the standalone build only.

## Model interface

The external `iv_ad` invokes the monograph's `InvariantsUniversality.Chapter8.OrdinaryAD.NaturalAD` on the ambient `ℕ`. `IU823FO.AD M` ranges over internal payoffs and strategies on `N M`. The latter cannot supply the former. In particular, an external choice of a representative at every argument is not a proof of internal fieldhood.

For the internal statement, the existing providers are `RR.ModelStatement` and `RR.ModelDegreeGraph`. In the namespaces `IU823FO IU8111 IU8114 RR.Internal`, take `M : Model.{u}`, `AD M`, `DC M`, `F : Real M → M.obj` with `DegreeMap F`. The graph version takes `H : M.obj` with `MapsDegrees M H` and passes to `pull M H` using `pull_degree`. The literal lower bound is `OnCone (fun x => ∃ y : Real M, F x = degree y ∧ TLe x y)`. Representatives in the internal selection must be existential over `Real M`. The two-test criterion must quantify over the model's oracle indices and levels in `N M`.

A model proof of these lines would need internal construction of the game payoff and strategy coding, a fixed-parameter slice and Fubini for adjoining, internal compact names and projection, and density and selection over the model-coded closed family. The ordinary fair measure and Mathlib Hilbert cube here use the ambient natural numbers. No internal versions of these arguments are claimed. The published internal random-below conclusion alone does not give the fixed-parameter identity needed in the adjoining proof.
