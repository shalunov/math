module
public import DLRGibbs


/-! Sample -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}

variable {n : ℕ} {δ : ℝ} {x : SiteX n → ℝ}
theorem expandSample (x : SiteX n → ℝ) (f : Spins n → ℝ) :
    (fun y => f (sampleP x y)) =
      fun y => ∑ a, (cylP x a).indicator (fun _ => f a) y := by
  classical
  funext y
  rw [sum_eq_single (sampleP x y)]
  · rw [Set.indicator_of_mem (show y ∈ cylP x (sampleP x y) from rfl)]
  · exact fun a _ h => Set.indicator_of_notMem (show y ∉ cylP x a from Ne.symm h) _
  · simp

variable [IsProbabilityMeasure μ]

theorem sampleIntP (x : SiteX n → ℝ) (f : Spins n → ℝ) :
    Integrable (fun y => f (sampleP x y)) μ := by
  rw [expandSample]
  exact integrable_finsetSum _ fun a _ => (integrable_const _).indicator (cylinderMeas x a)

theorem priorTest (p : RateP Γ μ) (u : 0 < δ) (r : regular δ x) (f : Spins n → ℝ) :
    (∫ y, f (sampleP x y) ∂μ) = (1/2)*∑ a, freeP (rho Γ δ) a * f a := by
  rw [expandSample, integral_finsetSum _ (fun a _ =>
    (integrable_const _).indicator (cylinderMeas x a)),mul_sum]
  apply sum_congr rfl
  intro a _
  rw [integral_indicator_const _ (cylinderMeas x a),smul_eq_mul,priorMesh p u r, mul_assoc]

def evalWtP (g : Grid) (m : ℕ) (T h : ℝ) (K : ℝ → ℝ) (z : PathP) (a : Spins (g.edges m)) :=
  pinsP (sampleIndex g m (-T)) (sampleIndex g m T) (bitP z (-T)) (bitP z T) a *
    Real.exp (actP (g.step m) K (site g m)
      (fun j => h + exteriorP K T z (site g m j)) (maskP T (site g m) a))

def meshWtP (g : Grid) (m : ℕ) (T h : ℝ) (K : ℝ → ℝ) (z y : PathP) :=
  evalWtP g m T h K z (sampleP (site g m) y)
def pinLawP (g : Grid) (m : ℕ) (T Γ h : ℝ) (K : ℝ → ℝ) (z : PathP) :=
  winP Γ (g.step m) h K (site g m) T (exteriorP K T z)
    (sampleIndex g m (-T)) (sampleIndex g m T) (bitP z (-T)) (bitP z T)

def ratioP (μ : Measure PathP) (w f : PathP → ℝ) :=
  (∫ y, w y * f y ∂μ) / (∫ y, w y ∂μ)

theorem meshRatio (p : RateP Γ μ) (g : Grid) (m : ℕ) (T h : ℝ) (K : ℝ → ℝ) (z : PathP)
    (f : Spins (g.edges m) → ℝ) :
    ratioP μ (meshWtP g m T h K z) (fun y => f (sampleP (site g m) y)) =
      (∑ a, pinLawP g m T Γ h K z a * f a)/massP (pinLawP g m T Γ h K z) := by
  have d := priorTest p (g.pos m) (sites g m)
  unfold ratioP meshWtP
  rw [d (fun a => evalWtP g m T h K z a * f a),d (evalWtP g m T h K z),
    mul_div_mul_left _ _ (by norm_num : (1:ℝ)/2 ≠ 0)]
  simp only [pinLawP,winP,evalWtP,massP,mul_assoc]

end Marked
end
end

/-! Lone -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}

theorem wtPassP (g : Grid) (T h : ℝ) (sk : Spectral K) (hi : Integrable K) (z y : PathP) :
    Tendsto (fun m => meshWtP g m T h K z y) atTop (𝓝 (lineWtP T h K z y)) := by
  let c : ℝ := if bitP y (-T) = bitP z (-T) ∧ bitP y T = bitP z T then 1 else 0
  have v : lineWtP T h K z y = c*Real.exp (lineActP T h K z y) := by
    unfold c lineWtP;split <;> simp
  rw [v]
  apply ((meshPass g T h sk hi z y).rexp.const_mul c).congr'
  filter_upwards [cellBit g y (-T),cellBit g y T] with m a b
  change c * Real.exp _ = (if bitP y (sampleTime g m (-T)) = bitP z (-T) ∧
    bitP y (sampleTime g m T) = bitP z T then 1 else 0) * Real.exp (meshActP g m T h K z y)
  rw [a,b]

theorem wtDomP (g : Grid) (T h : ℝ) (p : Profile K) (z y : PathP) {m : ℕ}
    (u : g.step m ≤ 1) : ‖meshWtP g m T h K z y‖ ≤ Real.exp (actCapP T h K) := by
  unfold meshWtP evalWtP pinsP
  split
  · rw [one_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (meshBound g T h p z y u))
  · simpa using (Real.exp_pos (actCapP T h K)).le

variable [IsProbabilityMeasure μ]

theorem meshWtInt (g : Grid) (m : ℕ) (T h : ℝ) (K : ℝ → ℝ) (z : PathP) :
    Integrable (meshWtP g m T h K z) μ :=
  sampleIntP (site g m) (evalWtP g m T h K z)

theorem meshL1 (μ : Measure PathP) [IsProbabilityMeasure μ] (g : Grid) (T h : ℝ)
    (sk : Spectral K) (hi : Integrable K) (z : PathP) :
    Tendsto (fun m => ∫ y, ‖meshWtP g m T h K z y - lineWtP T h K z y‖ ∂μ) atTop (𝓝 0) := by
  have l := wtInt (μ:=μ) g sk hi T h z
  rw [← integral_zero PathP ℝ (μ:=μ)]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 2*Real.exp (actCapP T h K))
  · exact Eventually.of_forall fun m =>
      ((meshWtInt g m T h K z).sub l).norm.aestronglyMeasurable
  · filter_upwards [g.fine.eventually (gt_mem_nhds zero_lt_one)] with m e
    filter_upwards with y
    rw [norm_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (wtDomP g T h (bath_profile sk hi) z y e.le) (wtBound g sk hi T h z y))
  · exact integrable_const _
  · filter_upwards with y
    simpa using ((wtPassP g T h sk hi z y).sub_const (lineWtP T h K z y)).norm

end Marked
end
end

/-! Moving -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}

variable [IsProbabilityMeasure μ]
theorem movingRatio (g : Grid) (a : 0 < Γ) (sk : Spectral K) (hi : Integrable K)
    (p : RateP Γ μ) (t : 0 < T) (h : ℝ) (z : PathP) (f : ℕ → PathP → ℝ)
    (me : ∀ m, Measurable (f m)) (bdd : ∀ m y, |f m y| ≤ 1) :
    Tendsto (fun m => ratioP μ (meshWtP g m T h K z) (f m) -
      ratioP μ (lineWtP T h K z) (f m)) atTop (𝓝 0) := by
  let w := fun m => meshWtP g m T h K z
  let v := lineWtP T h K z
  let D := fun m => ∫ y, w m y ∂μ
  let d := ∫ y, v y ∂μ
  let J := fun m => ∫ y, w m y * f m y ∂μ
  let I := fun m => ∫ y, v y * f m y ∂μ
  have vp : 0 < d := normPosP g a sk hi p t h z
  have vi : Integrable v μ := wtInt g sk hi T h z
  have wi (m) : Integrable (w m) μ := meshWtInt _ _ _ _ _ _
  have fo (m y) : ‖f m y‖ ≤ 1 := by rw [Real.norm_eq_abs];exact bdd m y
  have lim : Tendsto D atTop (𝓝 d) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (meshL1 μ g T h sk hi z)
    unfold D d
    rw [← integral_sub (wi m) vi]
    exact norm_integral_le_integral_norm _
  have num : Tendsto (fun m => J m - I m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) (meshL1 μ g T h sk hi z)
    unfold J I
    rw [← integral_sub ((wi m).mul_bdd (me m).aestronglyMeasurable (ae_of_all _ (fo m)))
      (vi.mul_bdd (me m).aestronglyMeasurable (ae_of_all _ (fo m)))]
    apply norm_integral_le_of_norm_le ((wi m).sub vi).norm
    filter_upwards with y
    rw [← sub_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (fo _ _)
  have inv := lim.inv₀ vp.ne'
  have b : Tendsto (fun m => I m * ((D m)⁻¹ - d⁻¹)) atTop (𝓝 0) := by
    have r : Tendsto (fun m => d * ‖(D m)⁻¹ - d⁻¹‖) atTop (𝓝 0) := by
      simpa using ((inv.sub_const d⁻¹).norm.const_mul d)
    refine squeeze_zero_norm (fun m => ?_) r
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply norm_integral_le_of_norm_le vi
    filter_upwards with y
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ v y from wtNN _ _ _ _ _)]
    exact mul_le_of_le_one_right (wtNN _ _ _ _ _) (fo _ _)
  have z₀ : Tendsto (fun m => (J m-I m)*(D m)⁻¹ + I m * ((D m)⁻¹ - d⁻¹)) atTop (𝓝 0) := by
    simpa using (num.mul inv).add b
  apply z₀.congr
  intro m
  change _ = J m / D m - I m / d
  simp only [div_eq_mul_inv]
  ring

end Marked
end
end


#check Marked.expandSample
#print axioms Marked.expandSample
#check Marked.sampleIntP
#print axioms Marked.sampleIntP
#check Marked.priorTest
#print axioms Marked.priorTest
#check Marked.meshRatio
#print axioms Marked.meshRatio
#check Marked.wtPassP
#print axioms Marked.wtPassP
#check Marked.wtDomP
#print axioms Marked.wtDomP
#check Marked.meshWtInt
#print axioms Marked.meshWtInt
#check Marked.meshL1
#print axioms Marked.meshL1
#check Marked.movingRatio
#print axioms Marked.movingRatio
