module

public import Paper3.RawBounds
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset ProbabilityTheory
namespace Paper3.Distinct
open Interp Thermo
variable {Ω ι κ : Type} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
variable {A : ι → Ω → ℝ} {H : κ → Ω → ℝ} (μ : Measure Ω) [IsFiniteMeasure μ]
theorem decouple (hm : 0 < μ.real Set.univ) (hA : ∀ i, B (A i)) (hH : ∀ i, B (H i))
    {D : ℝ} (hd : ∀ w, half H w ≤ D) :
    mean μ A ≤ mean μ (Sum.elim A H) ∧ mean μ (Sum.elim A H) ≤ mean μ A + D := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)
  have hp : MeasurePreserving e (Conc.product (ι ⊕ κ)) ((Conc.product ι).prod (Conc.product κ)) :=
    measurePreserving_sumPiEquivProdPi (X:=fun _ : ι ⊕ κ => ℝ) (fun _ => Conc.normal)
  let F (z : (ι → ℝ) × (κ → ℝ)) :=
    Real.log (Interp.Z (tilt μ (raw A z.1)) (raw H z.2))
  have he (g : ι ⊕ κ → ℝ) : F (e g) = Real.log (Interp.Z μ (raw (Sum.elim A H) g)) := by
    change Real.log (Interp.Z (tilt μ (raw A (g ∘ Sum.inl))) (raw H (g ∘ Sum.inr))) = _
    rw [Interp.Z,tilt_integral _ (raw_B hA _)]
    simp only [Interp.Z,raw,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
      ← Real.exp_add]
  have hi : Integrable F ((Conc.product ι).prod (Conc.product κ)) := by
    rw [← hp.integrable_comp_emb e.measurableEmbedding]
    simp only [Function.comp_def,he]
    exact raw_int μ hm (Sum.rec hA hH)
  have hj : mean μ (Sum.elim A H) = ∫ g, mean (tilt μ (raw A g)) H ∂Conc.product ι := by
    have hh := (hp.integral_comp' F).trans (integral_prod F hi)
    simp only [he] at hh
    exact hh
  rw [hj]
  have hh (g : ι → ℝ) :
      Real.log (Interp.Z μ (raw A g)) ≤ mean (tilt μ (raw A g)) H ∧
      mean (tilt μ (raw A g)) H ≤ Real.log (Interp.Z μ (raw A g)) + D := by
    have := tilt_fin μ (raw_B hA g)
    have hv := tilt_pos μ hm (raw_B hA g)
    rw [← tilt_mass _ (raw_B hA g)]
    exact ⟨raw_lower _ hv hH,raw_upper _ hv hH hd⟩
  have h₁ := raw_int μ hm hA
  refine ⟨integral_mono h₁ hi.integral_prod_left (fun g => (hh g).1),?_⟩
  have hu := integral_mono hi.integral_prod_left (h₁.add (integrable_const D)) (fun g => (hh g).2)
  simp only [Pi.add_apply] at hu
  rw [integral_add h₁ (integrable_const D),integral_const,probReal_univ,one_smul] at hu
  exact hu
end Paper3.Distinct
