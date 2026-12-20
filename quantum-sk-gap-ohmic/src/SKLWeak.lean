module
public import SKLNormal
public import SKCloneBridgeWeakLaplace

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
open ScalarCascade
variable {Γ β s q t u v a b m δ C : ℝ} {D : Kern} {hg : 0 < Γ} {hb : 0 < β}
variable {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
variable {L : Kernel ℝ (History 1)} [IsMarkovKernel L]
variable {μ ν : Measure ℝ} {F : Filter ℕ} {w : ℕ → ℝ} {P : ℕ → Measure ℝ}

def LapTest (P : ℕ → Measure ℝ) (ν base : Measure ℝ) (F : Filter ℕ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → Integrable f base →
    Tendsto (fun k => ∫ x, f x ∂P k) F (𝓝 (∫ x, f x ∂ν))

theorem l_extract {base : Measure ℝ} [IsFiniteMeasure base] (h : ∀ᶠ k in atTop, P k ≤ base) :
    ∃ (U : Ultrafilter ℕ) (ν : Measure ℝ), (U : Filter ℕ) ≤ atTop ∧ ν ≤ base ∧
      LapTest P ν base U := by
  let B : FiniteMeasure ℝ := ⟨base,inferInstance⟩
  let p (k : ℕ) : FiniteMeasure ℝ := if a : P k ≤ base then ⟨P k,isFiniteMeasure_of_le base a⟩ else 0
  have r : ∀ k, (p k).toMeasure ≤ B.toMeasure := by
    intro k
    by_cases a : P k ≤ base
    · simp [p,a]; exact a
    · simp [p,a]; exact Measure.zero_le _
  obtain ⟨U,l,t,j,v⟩ := clone_bridge_dominated_weak_limit B p r
  refine ⟨U,l.toMeasure,t,v,?_⟩
  intro f c i
  apply (clone_bridge_weak_integral_of_dominated (Eventually.of_forall r) v j c i).congr'
  filter_upwards [h.filter_mono t] with k hk
  simp [p,hk]

theorem l_set (h : ν ≤ lBase v u C) : integrableExpSet id ν = univ := by
  exact eq_univ_of_forall fun t => (l_base_exp v u C t).mono_measure h


theorem l_analytic (h : ν ≤ lBase v u C) : AnalyticOnNhd ℝ (mgf id ν) univ := by
  simpa only [l_set h,interior_univ] using (analyticOnNhd_mgf (X:=id) (μ:=ν))

theorem l_entire (h : ν ≤ lBase v u C) : AnalyticOnNhd ℂ (complexMGF id ν) univ := by
  intro z _
  exact analyticOnNhd_complexMGF _ (by simp [l_set h])

theorem l_ci (h : ν ≤ lBase v u C) (z : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (z*x)) ν := by
  apply ((l_base_exp v u C z.re).mono_measure h).mono' (by fun_prop)
  exact Eventually.of_forall fun x => by simp [Complex.norm_exp]

theorem l_point (p : ∀ᶠ k in F, P k ≤ lBase v u C) (n : ν ≤ lBase v u C)
    (t : LapTest P ν (lBase v u C) F) (z : ℂ) :
    Tendsto (fun k => complexMGF id (P k) z) F (𝓝 (complexMGF id ν z)) := by
  let f (x : ℝ) := Complex.exp (z*x)
  have i : Integrable f (lBase v u C) := l_ci le_rfl z
  have a := t _ (show Continuous (fun x => (f x).re) by unfold f; fun_prop) i.re
  have b := t _ (show Continuous (fun x => (f x).im) by unfold f; fun_prop) i.im
  have e (μ : Measure ℝ) (h : μ ≤ lBase v u C) :
      (↑(∫ x, (f x).re ∂μ) : ℂ) + ↑(∫ x, (f x).im ∂μ) * Complex.I = complexMGF id μ z := by
    rw [show (∫ x, (f x).re ∂μ) = (∫ x, f x ∂μ).re from integral_re (i.mono_measure h),
        show (∫ x, (f x).im ∂μ) = (∫ x, f x ∂μ).im from integral_im (i.mono_measure h),
        Complex.re_add_im]
    rfl
  rw [← e ν n]
  apply ((Complex.continuous_ofReal.continuousAt.tendsto.comp a).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp b).mul_const Complex.I)).congr'
  filter_upwards [p] with k hk using e _ hk

-- REPORTS
end SK
end
end
#check SK.l_extract
#print axioms SK.l_extract
#check SK.l_set
#print axioms SK.l_set
#check SK.l_analytic
#print axioms SK.l_analytic
#check SK.l_entire
#print axioms SK.l_entire
#check SK.l_ci
#print axioms SK.l_ci
#check SK.l_point
#print axioms SK.l_point
