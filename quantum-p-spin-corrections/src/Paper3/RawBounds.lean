module

public import Paper3.Raw
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset ProbabilityTheory
namespace Paper3.Distinct
open Interp Thermo
variable {Ω ι κ : Type} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
variable {A : ι → Ω → ℝ} {H : κ → Ω → ℝ} (μ : Measure Ω) [IsFiniteMeasure μ]
theorem zero_coord (i : ι) :
    Integrable (fun g => g i) (Conc.product ι) ∧
    (∫ g, g i ∂Conc.product ι) = 0 := by
  have h := measurePreserving_eval (fun _ : ι => Conc.normal) i
  have hi : Integrable id Conc.normal := (memLp_id_gaussianReal 1).integrable (by simp)
  refine ⟨h.integrable_comp_of_integrable hi,?_⟩
  have he := integral_map (μ:=Conc.product ι) h.measurable.aemeasurable measurable_id.aestronglyMeasurable
  rw [h.map_eq] at he
  exact he.symm.trans integral_id_gaussianReal

theorem support_log (hm : 0 < μ.real Set.univ) {f : Ω → ℝ} (hf : B f) :
    (∫ w, f w ∂μ) + μ.real Set.univ * Real.log (μ.real Set.univ) ≤
      μ.real Set.univ * Real.log (Interp.Z μ f) := by
  let c := Real.log (μ.real Set.univ) - Real.log (Interp.Z μ f)
  have hp := positive μ hm hf
  have h := integral_mono ((hf.int μ).add (integrable_const (c+1)))
    ((hf.es.int μ).mul_const (Real.exp c)) (fun w => by
      simp only [Pi.add_apply,← Real.exp_add,← add_assoc]
      exact Real.add_one_le_exp _)
  simp only [Pi.add_apply] at h
  rw [integral_add (hf.int μ) (integrable_const _),integral_const,smul_eq_mul,
    integral_mul_const] at h
  have he : Interp.Z μ f * Real.exp c = μ.real Set.univ := by
    unfold c
    rw [Real.exp_sub,Real.exp_log hm,Real.exp_log hp,mul_div_cancel₀ _ hp.ne']
  change _ ≤ Interp.Z μ f * Real.exp c at h
  rw [he] at h
  unfold c at h
  linarith

theorem raw_lower (hm : 0 < μ.real Set.univ) (hA : ∀ i, B (A i)) :
    Real.log (μ.real Set.univ) ≤ mean μ A := by
  let t (i : ι) := ∫ w, A i w ∂μ
  have he (g : ι → ℝ) : (∫ w, raw A g w ∂μ) = ∑ i, t i * g i := by
    rw [show raw A g = fun w => ∑ i, A i w*g i from rfl,
      integral_finsetSum _ (fun i _ => ((hA i).int μ).mul_const (g i))]
    simp only [integral_mul_const,t]
  have hi := fun i => (zero_coord i).1.const_mul (t i)
  let c := μ.real Set.univ * Real.log (μ.real Set.univ)
  have hs := integrable_finsetSum univ fun i _ => hi i
  have h := integral_mono (hs.add (integrable_const c)) ((raw_int μ hm hA).const_mul
    (μ.real Set.univ)) (fun g => by
      have hh := support_log μ hm (raw_B hA g)
      rw [he] at hh
      exact hh)
  simp only [Pi.add_apply] at h
  rw [integral_add hs (integrable_const _),integral_finsetSum _ (fun i _ => hi i),
    integral_const,probReal_univ,one_smul,integral_const_mul] at h
  have hz (i : ι) : (∫ g, t i*g i ∂Conc.product ι) = 0 := by
    rw [integral_const_mul,(zero_coord i).2,mul_zero]
  simp only [hz,sum_const_zero,zero_add] at h
  exact le_of_mul_le_mul_left h hm

theorem raw_upper (hm : 0 < μ.real Set.univ) (hA : ∀ i, B (A i))
    {D : ℝ} (hd : ∀ w, half A w ≤ D) : mean μ A ≤ Real.log (μ.real Set.univ) + D := by
  obtain ⟨hi,he⟩ := raw_moment μ hA
  have h (g : ι → ℝ) := Real.exp_log (positive μ hm (raw_B hA g))
  have hi' : Integrable (fun g => Real.exp (Real.log (Interp.Z μ (raw A g)))) (Conc.product ι) := by
    simp only [h]; exact hi
  have hj := Conc.jensen (raw_int μ hm hA) hi'
  simp only [h,he] at hj
  apply Real.exp_le_exp.mp
  rw [Real.exp_add,Real.exp_log hm]
  apply hj.trans
  have hu := integral_mono ((half_B hA).es.int μ) (integrable_const (Real.exp D))
    (fun w => Real.exp_le_exp.mpr (hd w))
  rw [integral_const,smul_eq_mul] at hu
  exact hu
end Paper3.Distinct
