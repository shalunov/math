module
public import SKFrequency
public import SKSpectralMean
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical Topology
namespace SK

def coldLaplaceLag (ν : SpectrumP) (t : ℝ) : ℝ :=
  ∫ w,Real.exp (-t*w) ∂(ν : Measure ℝ)

/-- Exact R102 cold folded-to-Laplace error at fixed physical time,
uniform over every nonnegative frequency, including zero. -/
theorem thermal_cold_frequency_bound {β t w : ℝ}
    (ht : 0≤t) (hbt : t<β) (hw : 0≤w) :
    0≤thermal β t w-Real.exp (-t*w) ∧
    thermal β t w-Real.exp (-t*w)≤2*t*Real.exp (-1)/(β-t) := by
  let e := Real.exp (-(β-t)*w)
  let q := Real.exp (-(2*t)*w)
  let d := 1+Real.exp (-β*w)
  have hdp : 0<d := by dsimp [d]; positivity
  have h1 : 1≤d := by dsimp [d]; linarith [Real.exp_pos (-β*w)]
  have hβ : 0<β := ht.trans_lt hbt
  have hq : q≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hE : thermal β t w-Real.exp (-t*w)=e*(1-q)/d := by
    have hh : Real.exp (-t*w)*Real.exp (-β*w)=e*q := by
      dsimp [e,q]
      rw [←Real.exp_add,←Real.exp_add]
      congr 1
      ring
    unfold thermal
    change (Real.exp (-t*w)+e)/d-Real.exp (-t*w)=_
    apply (eq_div_iff hdp.ne').mpr
    rw [sub_mul,div_mul_cancel₀ _ hdp.ne']
    unfold d
    rw [mul_add,hh]
    ring
  rw [hE]
  have he : 0≤e := (Real.exp_pos _).le
  have hq' : 1-q≤2*t*w := by
    have h := Real.add_one_le_exp (-(2*t)*w)
    dsimp [q]
    linarith
  have hb : 0<β-t := sub_pos.mpr hbt
  have he' : w*e≤Real.exp (-1)/(β-t) := by
    apply (le_div_iff₀ hb).mpr
    have h := Real.mul_exp_neg_le_exp_neg_one ((β-t)*w)
    have hh : -((β-t)*w)= -(β-t)*w := by ring
    rw [hh] at h
    change w * Real.exp (-(β-t)*w)*(β-t) ≤ _
    simpa only [mul_left_comm,mul_comm,mul_assoc] using h
  refine ⟨div_nonneg (mul_nonneg he (sub_nonneg.mpr hq)) hdp.le,?_⟩
  calc
    _ ≤ e*(1-q) := (div_le_iff₀ hdp).mpr
      (le_mul_of_one_le_right (mul_nonneg he (sub_nonneg.mpr hq)) h1)
    _ ≤ e*(2*t*w) := mul_le_mul_of_nonneg_left hq' he
    _ = (2*t)*(w*e) := by ring
    _ ≤ (2*t)*(Real.exp (-1)/(β-t)) := mul_le_mul_of_nonneg_left he' (by positivity)
    _ = _ := by ring

theorem cold_laplace_integrable {ν : SpectrumP} (hν : NonnegFreq ν) {t : ℝ} (ht : 0≤t) :
    Integrable (fun w=>Real.exp (-t*w)) (ν : Measure ℝ) := by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards [hν] with w hw
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_one_iff.mpr
  nlinarith

theorem thermal_cold_lag_bound {β t : ℝ} {ν : SpectrumP}
    (hν : NonnegFreq ν) (ht : 0≤t) (hbt : t<β) :
    0≤thermalLag β ν t-coldLaplaceLag ν t ∧
      thermalLag β ν t-coldLaplaceLag ν t≤2*t*Real.exp (-1)/(β-t) := by
  have hβ : 0<β := ht.trans_lt hbt
  unfold thermalLag coldLaplaceLag
  rw [←integral_sub (thermal_integrable hβ ⟨ht,hbt.le⟩ hν) (cold_laplace_integrable hν ht)]
  constructor
  · exact integral_nonneg_of_ae (hν.mono fun w hw=>(thermal_cold_frequency_bound ht hbt hw).1)
  · have h := integral_mono_ae
      ((thermal_integrable hβ ⟨ht,hbt.le⟩ hν).sub (cold_laplace_integrable hν ht))
      (integrable_const (2*t*Real.exp (-1)/(β-t)))
      (hν.mono fun w hw=>(thermal_cold_frequency_bound ht hbt hw).2)
    simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul,Pi.sub_apply] using h

/-- Source-normalized replacement of already identified finite-circle
lag tests by Laplace tests in the second, cold limit only. -/
theorem cold_laplace_of_thermal {u : ℝ→SpectrumP} {c : ℝ→ℝ}
    (hu : ∀ᶠ β in atTop,NonnegFreq (u β))
    (hl : ∀ t>0,Tendsto (fun β=>thermalLag β (u β) t) atTop (𝓝 (c t))) :
    ∀ t≥0,Tendsto (fun β=>coldLaplaceLag (u β) t) atTop (𝓝 (if t=0 then 1 else c t)) := by
  intro t ht
  by_cases h₀ : t=0
  · subst t
    simp [coldLaplaceLag]
  rw [if_neg h₀]
  have htp : 0<t := lt_of_le_of_ne ht (Ne.symm h₀)
  have hAt : Tendsto (fun β : ℝ=>β-t) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using (tendsto_id.atTop_add (g:=fun _ : ℝ=>-t) tendsto_const_nhds)
  have herr : Tendsto (fun β : ℝ=>2*t*Real.exp (-1)/(β-t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hAt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using (hl t htp).sub herr) (hl t htp)
  · filter_upwards [hu,eventually_gt_atTop t] with β hν hβ
    exact sub_le_comm.mp (thermal_cold_lag_bound hν ht hβ).2
  · filter_upwards [hu,eventually_gt_atTop t] with β hν hβ
    exact sub_nonneg.mp (thermal_cold_lag_bound hν ht hβ).1

end SK
end

#print axioms SK.thermal_cold_frequency_bound
#print axioms SK.thermal_cold_lag_bound
#print axioms SK.cold_laplace_of_thermal
