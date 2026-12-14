module

public import Minkowski50.SpecFinish
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50BaseOneMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance m50BaseOneHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50BaseOneProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open UnitAddTorus
namespace Inhomogeneous
open Cert
variable {n : ℕ}

lemma abs_sq_one {x : ℝ} (h : |x| = 1) : x^2 = 1 := by
  rw [← sq_abs,h,one_pow]

lemma squared_one {A : Mat 1} (h : |A.det| = 1) (v : Vec 1) :
    squared (A *ᵥ v) = v 0^2 := by
  rw [det_fin_one] at h
  simp [squared,mulVec,dotProduct,mul_pow,abs_sq_one h]

lemma cubic_one {A : Mat 1} (h : |A.det| = 1) : Cubic A := by
  rw [det_fin_one] at h
  refine ⟨1,?_,by simp,?_⟩
  · intro i j
    fin_cases i; fin_cases j
    exact ⟨1,by simp⟩
  · rw [Matrix.mul_one]
    ext i j
    fin_cases i; fin_cases j
    simpa [Matrix.mul_apply,Fin.sum_univ_one,pow_two] using abs_sq_one h

lemma short_one {A : Mat 1} (h : |A.det| = 1) : short A = 1 := by
  have hv : ZVec (fun _ : Fin 1 => 1) := fun _ => ⟨1,by simp⟩
  have hv' : (fun _ : Fin 1 => (1:ℝ)) ≠ 0 := by simp [funext_iff]
  refine le_antisymm (by simpa [squared_one h] using short_le A hv hv') ?_
  unfold short
  refine le_csInf ⟨_,_,hv,hv',rfl⟩ ?_
  rintro r ⟨v,hz,hne,rfl⟩
  obtain ⟨a,ha⟩ := hz 0
  have ha' : a ≠ 0 := by
    intro h0
    apply hne
    ext i; fin_cases i
    simpa [h0] using ha
  rw [squared_one h,ha]
  have he : (1:ℤ) ≤ a^2 := by nlinarith [sq_pos_of_ne_zero ha']
  exact_mod_cast he

lemma M_one {A : Mat 1} (h : |A.det| = 1) : M A ≤ 1/12 := by
  let e := MeasurableEquiv.funUnique (Fin 1) UnitAddCircle
  have hp := (volume_preserving_funUnique (Fin 1) UnitAddCircle).symm e
  unfold M μ
  refine (hp.integral_comp e.symm.measurableEmbedding (Q A)).symm.trans_le ?_
  have he := UnitAddCircle.intervalIntegral_preimage (-(1:ℝ)/2) (fun t => Q A (e.symm t))
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one,one_smul] at he
  refine he.symm.trans_le ?_
  have hc : Continuous (fun t : ℝ => Q A (e.symm (t:UnitAddCircle))) :=
    (cont_Q A).comp (quotient_circle.continuous.comp
      (show Continuous (fun t : ℝ => (fun _ : Fin 1 => t)) by fun_prop))
  refine (intervalIntegral.integral_mono_on (by norm_num)
    (hc.intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ => t^2) by fun_prop).intervalIntegrable _ _) ?_).trans ?_
  · intro t _
    simpa [squared_one h] using (show Q A (e.symm (t:UnitAddCircle)) ≤
      squared (A *ᵥ (fun _ => t)) from Q_le_sq A _)
  · rw [integral_pow]
    norm_num

theorem geometry_base : ∀ c m e, stableCases 1 c m e → c = 1 ∧ 0 ≤ m ∧ e := by
  rintro _ _ e ⟨A,hA,rfl,rfl,he⟩
  refine ⟨short_one (dual_det hA.1),?_,he.mpr (cubic_one hA.1)⟩
  norm_num
  linarith [M_one hA.1]

end Inhomogeneous
end
