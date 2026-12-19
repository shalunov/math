module

public import Paper3.LapTypical
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {μ ν : Measure Loop} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {h f : Loop → ℝ} {δ ε r : ℝ}
omit [IsProbabilityMeasure μ] in
theorem Density.logs (a : Density μ h) (n : ℕ) :
    Integrable (total (fun x => Real.log (h x))) (law (changeLaw μ h) n) ∧
    (∫ w, total (fun x => Real.log (h x)) w ∂law (changeLaw μ h) n) = n*entropy μ h := by
  have := a.prob
  let m := changeLaw μ h
  have hi (i : Fin n) (_ : i ∈ univ) : Integrable (fun w => Real.log (h (w i))) (law m n) :=
    (measurePreserving_eval (fun _ : Fin n => m) i).integrable_comp_of_integrable a.log_int
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold total
  rw [integral_finsetSum _ hi]
  have he (i : Fin n) : (∫ w, Real.log (h (w i)) ∂law m n) = entropy μ h := by
    have hm := measurePreserving_eval (fun _ : Fin n => m) i
    rw [← integral_map hm.measurable.aemeasurable
      (f:=fun x => Real.log (h x)) a.meas.log.aestronglyMeasurable,hm.map_eq]
    exact a.change _
  change (∑ i : Fin n, ∫ w, Real.log (h (w i)) ∂law m n) = _
  simp [he]

theorem Density.cost_test (a : Density μ h) {F : Paths n → ℝ} (hf : B F) :
    (∫ w, F w ∂law (changeLaw μ h) n) - n*entropy μ h + 1 ≤
      ∫ w, Real.exp (F w) ∂law μ n := by
  have := a.prob
  let L := total (n:=n) (fun x => Real.log (h x))
  let G := fun w => F w - L w + 1
  let d := fun w : Paths n => ∏ i, h (w i)
  have hd : Measurable d := by have := a.meas; unfold d; fun_prop
  have hn (w : Paths n) : 0 ≤ d w := prod_nonneg fun _ _ => a.nn _
  have hi := hf.int (law (changeLaw μ h) n)
  obtain ⟨hl,he⟩ := a.logs n
  have hg : Integrable G (law (changeLaw μ h) n) := (hi.sub hl).add (integrable_const _)
  have hh : (∫ w, G w ∂law (changeLaw μ h) n) =
      (∫ w, F w ∂law (changeLaw μ h) n)-n*entropy μ h + 1 := by
    unfold G L
    rw [integral_add (hi.sub' hl) (integrable_const _),integral_sub hi hl,he]
    simp
  rw [← hh,a.tensor,integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [a.tensor,integrable_withDensity_iff hd.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hg
  change Integrable (fun w => G w * (ENNReal.ofReal (d w)).toReal) (law μ n) at hg
  change (∫ w, (ENNReal.ofReal (d w)).toReal * G w ∂law μ n) ≤ _
  simp only [ENNReal.toReal_ofReal (hn _)] at hg ⊢
  refine integral_mono (by simpa only [mul_comm] using hg) (hf.es.int _) ?_
  intro w
  have hu : d w ≤ Real.exp (L w) := by
    unfold L total
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => a.nn _) (fun i _ => by
      rcases (a.nn (w i)).eq_or_lt with hx|hx
      · exact hx.ge.trans (Real.exp_pos _).le
      exact (Real.exp_log hx).ge)
  refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (F w - L w)) (hn w)).trans ?_
  refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,show L w + (F w - L w) = F w by ring]
end Paper3.Lap
