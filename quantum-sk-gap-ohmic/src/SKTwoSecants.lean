module
public import SKBathFluctuation

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {b f : P → ℝ} {F : ι → P → ℝ}
variable {k : ℕ}

theorem two_sided_exp (v : Tame f) (A B c : ℝ)
    (ha : c ≤ A) (hb : -c ≤ B) :
    (∫ x, |f x-c| ∂μ) ≤ A+B+|Real.log (expoZ μ f)-A|+
      |Real.log (expoZ μ (fun p => -f p))-B|+2 := by
  let g := fun p => -f p
  have t : Tame g := by simpa [g] using tame_mul (tame_const (-1)) v
  let V := expoZ μ f
  let W := expoZ μ g
  have a : 0 < V := expo_pos v
  have b : 0 < W := expo_pos t
  let D := A+B+|Real.log V-A|+|Real.log W-B|
  have l (x) : |f x-c| ≤ D + Real.exp (f x)/V + Real.exp (g x)/W := by
    apply abs_le.mpr
    have i := Real.add_one_le_exp (f x - Real.log V)
    have j := Real.add_one_le_exp (g x - Real.log W)
    rw [Real.exp_sub,Real.exp_log a] at i
    rw [Real.exp_sub,Real.exp_log b] at j
    have h : g x = -f x := rfl
    unfold D
    constructor <;> linarith [le_abs_self (Real.log V-A),le_abs_self (Real.log W-B),
      abs_nonneg (Real.log W-B),abs_nonneg (Real.log V-A),div_pos (Real.exp_pos (g x)) b,div_pos (Real.exp_pos (f x)) a]
  have i := (tame_int (μ:=μ) (tame_exp v)).div_const V
  have j := (tame_int (μ:=μ) (tame_exp t)).div_const W
  have y := integral_mono (tame_int (tame_sub v (tame_const c))).abs (((integrable_const D).add i).add j) l
  simp only [Pi.add_apply] at y
  erw [integral_add ((integrable_const D).add i) j,integral_add (integrable_const D) i,
    integral_const,probReal_univ,one_smul,integral_div,integral_div] at y
  change _ ≤ D+V/V+W/W at y
  rw [div_self a.ne',div_self b.ne'] at y
  change _ ≤ D+2
  linarith

-- REPORTS
end SK
end
end
#check SK.two_sided_exp
#print axioms SK.two_sided_exp
