# FirstJump import contract

The checked monograph package is `invariants-and-universality/lean/preserved-codex/a43-relative-randomness` in shalunov/math at `770747973d3b438194ff8a0ca5c55c2ee43d281f`. Its prepare.py uses provider commit `8460a860bba650934c176d30c69b5152e1217967`. Sources have to match stock.tsv. Use Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Ordinary Borel lifts

Use `import RR.Interfaces` for the definitions, `RR.Cone` for RR.cone_of_cofinal, `RR.Borel` for RR.borel and RR.borel_degree, `RR.Recovery` for RR.Slice.fixed_parameter, `RR.Mass` for RR.Mass.threshold_test, `RR.Universal` for RR.Universal.level, level_mass, avoid and raw_exact.

```lean
open MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix rawCylinder)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.JPCube (fairHaar)
```

Here `Tape` is definitionally `ℕ → Bool`, `join (x,y)` interleaves the coordinates. `ActualTuringLe x y` expresses oracle reducibility and `actualDegree x : ActualDegrees` is the quotient map. `jumpTape x` is the stack jump, with `jumpTape_index` and `stackQuery` for ordinary programs. Use `Evaluates (tapeNat x) (exprAt e) i a`. `MartinLofRelative x r` takes the oracle first. `fairTestBudget n` is `((2 : ℝ≥0∞)⁻¹)^(n+1)`. A uniform family means `∃ g : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle x) g ∧ ∀ n, V n = oracleEnumeratedLevel g n`. Use `RR.Cone P`, `RR.Invariant f`, `RR.Lift H f` and `RR.At H P`.

The source declaration of RR.Slice.fixed_parameter, with RR.Transport and RR.Enum open, follows.

```lean
theorem fixed_parameter (a : Cube.Point) {f : Tape → Tape} (hf : Measurable f)
    (hi : Invariant f)
    (h : ∀ᵐ v ∂fairHaar, Strict (Cube.name a v) (f (Cube.name a v))) :
    ∃ E : Record, (Reduces (Cube.cuts a) E ∧ ¬ Reduces E (Cube.cuts a)) ∧
      (∀ᵐ v ∂fairHaar,
        Reduces (graph (f (Cube.name a v))) (columns E (graph v)) ∧
        Reduces (columns E (graph v)) (graph (f (Cube.name a v)))) ∧
      (∃ Θ Ψ, Operator Θ ∧ Operator Ψ ∧ Separation.Good Θ Ψ E) := by
```

## Internal determinacy

`import RR.ModelStatement` supplies the statement vocabulary. `import RR.ModelA43` supplies `RR.Internal.ad`, `RR.Internal.ad_degree`. `import RR.EditionXII` joins the two branches. In `open IU823FO IU8111 IU8114 RR.Internal` the actual theorem has type

```lean
∀ M : Model.{u}, AD M → DC M → ∀ F : Real M → M.obj,
    DegreeMap F → OnCone (Raises F) →
    OnCone (RandomBelow F) ∧
    (OnCone (DegreeCE F) → OnCone (fun x => F x = degree (jump x)))
```

This quantifies over arbitrary models, including nonstandard ones. The natural numbers, reals and computations are internal (`N M`, `Real M`, `TLe`, `MartinLof`). An ordinary Borel proof only establishes the external branch. No assertion of AD for the ambient Lean universe is used.
