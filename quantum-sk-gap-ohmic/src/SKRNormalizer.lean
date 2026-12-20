module
public import SKRRowScore

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {ν₀ : Measure T} [IsProbabilityMeasure ν₀] {V : P × T → ℝ} {F : P × T → ℝ}

def rawSite (ν₀ : Measure T) (V : P × T → ℝ) (p : P) :=
  expoZ ν₀ (fun t => V (p,t))

theorem split_numerator (a : Tame f) (v : Tame V) (b : Tame F) (c : ℝ) :
    (∫ z, Real.exp (c + f z.1 + V z)*F z ∂μ.prod ν₀) =
    Real.exp c * expoZ μ f *
      ∫ p, rawSite ν₀ V p * (∫ t, F (p,t) ∂reweight ν₀ (fun t => V (p,t))) ∂reweight μ f := by
  have g := tame_add (tame_add (tame_const c) (pair_tame (r:=@Prod.fst P T) a measurable_fst)) v
  rw [integral_prod _ (tame_int (tame_mul (tame_exp g) b)),reweight_int a]
  rw [mul_assoc, mul_div_cancel₀ _ (expo_pos a).ne',← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [reweight_int (tame_row v p),rawSite,mul_div_cancel₀ _ (expo_pos (tame_row v p)).ne']
  simp only [Real.exp_add,mul_assoc]
  simp_rw [integral_const_mul]

theorem split_denominator (a : Tame f) (v : Tame V) (c : ℝ) :
    (∫ z, Real.exp (c + f z.1 + V z) ∂μ.prod ν₀) =
    Real.exp c * expoZ μ f * ∫ p, rawSite ν₀ V p ∂reweight μ f := by
  have g := split_numerator (μ:=μ) (ν₀:=ν₀) a v (tame_const 1) c
  have q (p : P) : (∫ _ : T, (1:ℝ) ∂reweight ν₀ (fun t => V (p,t))) = 1 := by
    have := reweight_prob ν₀ (tame_row v p)
    simp
  simpa only [q,mul_one] using g

theorem normalized_split (a : Tame f) (v : Tame V) (b : Tame F) (c : ℝ) :
    (∫ z, Real.exp (c + f z.1 + V z)*F z ∂μ.prod ν₀) /
      (∫ z, Real.exp (c + f z.1 + V z) ∂μ.prod ν₀) =
    (∫ p, rawSite ν₀ V p * (∫ t, F (p,t) ∂reweight ν₀ (fun t => V (p,t))) ∂reweight μ f) /
      (∫ p, rawSite ν₀ V p ∂reweight μ f) := by
  rw [split_numerator a v b,split_denominator a v]
  exact mul_div_mul_left _ _ (mul_pos (Real.exp_pos _) (expo_pos a)).ne'

theorem site_denominator_positive (a : Tame f) (v : Tame V) :
    0 < ∫ p, rawSite ν₀ V p ∂reweight μ f := by
  have g := tame_add (tame_add (tame_const 0) (pair_tame (r:=@Prod.fst P T) a measurable_fst)) v
  have k := expo_pos (μ:=μ.prod ν₀) g
  unfold expoZ at k
  rw [split_denominator a v 0] at k
  exact pos_of_mul_pos_right k (mul_pos (Real.exp_pos _) (expo_pos a)).le

-- REPORTS
end SK
end
end
#check SK.split_numerator
#print axioms SK.split_numerator
#check SK.split_denominator
#print axioms SK.split_denominator
#check SK.normalized_split
#print axioms SK.normalized_split
#check SK.site_denominator_positive
#print axioms SK.site_denominator_positive
