module

public import Paper3.EvenLimit
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset ProbabilityTheory
namespace Paper3.Distinct
open Interp Thermo
variable {Ω ι κ : Type} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
variable {A : ι → Ω → ℝ} {H : κ → Ω → ℝ} (μ : Measure Ω) [IsFiniteMeasure μ]
def raw (A : ι → Ω → ℝ) (g : ι → ℝ) (w : Ω) := ∑ i, A i w*g i
def gramK (A : ι → Ω → ℝ) (w v : Ω) := ∑ i, A i w*A i v
def half (A : ι → Ω → ℝ) (w : Ω) := gramK A w w / 2
def mean (A : ι → Ω → ℝ) :=
  ∫ g, Real.log (Interp.Z μ (raw A g)) ∂Conc.product ι

theorem raw_B (hA : ∀ i, B (A i)) (g : ι → ℝ) : B (raw A g) :=
  B.sum (F:=fun i w => A i w*g i) fun i => (hA i).mul (B.const _)
theorem half_B (hA : ∀ i, B (A i)) : B (half A) := by
  change B (fun w => (∑ i, A i w*A i w)/2)
  simp only [div_eq_mul_inv]
  exact (B.sum (F:=fun i w => A i w*A i w) fun i => (hA i).mul (hA i)).mul (B.const _)

omit [MeasurableSpace Ω] in
theorem expand (A : ι → Ω → ℝ) (g : ι → ℝ) (w : Ω) :
    Y A (fun _ => 1) g w = raw A g w - half A w := by
  simp only [Y,form,raw,half,gramK,one_mul,sum_sub_distrib,sum_div]
  congr 1
  · exact sum_congr rfl fun i _ => mul_comm _ _
  · exact sum_congr rfl fun i _ => by ring

omit [IsFiniteMeasure μ] in
theorem remove (hA : ∀ i, B (A i)) (g : ι → ℝ) :
    Interp.Z (tilt μ (half A)) (Y A (fun _ => 1) g) = Interp.Z μ (raw A g) := by
  rw [Interp.Z,tilt_integral μ (half_B hA)]
  simp only [expand,← Real.exp_add,add_sub_cancel,Interp.Z]

theorem raw_int (hm : 0 < μ.real Set.univ) (hA : ∀ i, B (A i)) :
    Integrable (fun g => Real.log (Interp.Z μ (raw A g))) (Conc.product ι) := by
  have := tilt_fin μ (half_B hA)
  have h := logZ_int _ (tilt_pos μ hm (half_B hA)) hA (c:=fun _ => 1) (by simp)
  simpa only [remove μ hA] using h

theorem gram_eq (hm : 0 < μ.real Set.univ) (hA : ∀ i, B (A i)) (hH : ∀ i, B (H i))
    (he : ∀ w v, gramK A w v = gramK H w v) : mean μ A = mean μ H := by
  have hh : half A = half H := funext fun w => congrArg (· / 2) (he w w)
  have := tilt_fin μ (half_B hA)
  have hp := tilt_pos μ hm (half_B hA)
  have e := (comparison _ hp hH hA (fun w v => (he w v).ge)).antisymm
    (comparison _ hp hA hH (fun w v => (he w v).le))
  unfold freeEnergy at e
  simp_rw [remove μ hA,hh,remove μ hH] at e
  exact e

omit [MeasurableSpace Ω] in
theorem laplace (A : ι → Ω → ℝ) (w : Ω) :
    (∫ g, Real.exp (raw A g w) ∂Conc.product ι) = Real.exp (half A w) := by
  simp_rw [raw,Real.exp_sum]
  unfold Conc.product half gramK
  rw [integral_fintype_prod_eq_prod (fun i x => Real.exp (A i w * x)),sum_div,Real.exp_sum]
  exact prod_congr rfl fun i _ => by rw [Conc.mg,sq]

theorem raw_moment (hA : ∀ i, B (A i)) :
    Integrable (fun g => Interp.Z μ (raw A g)) (Conc.product ι) ∧
    (∫ g, Interp.Z μ (raw A g) ∂Conc.product ι) = Interp.Z μ (half A) := by
  let f (z : Ω × (ι → ℝ)) := Real.exp (raw A z.2 z.1)
  have hf : Measurable f := (Finset.measurable_sum univ (fun i _ =>
    ((hA i).meas.comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd))).exp
  have hi : Integrable f (μ.prod (Conc.product ι)) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun w => Integrable.of_integral_ne_zero
        ((laplace A w).trans_ne (Real.exp_pos _).ne')
    · simp only [f,Real.norm_of_nonneg (Real.exp_pos _).le,laplace]
      exact (half_B hA).es.int μ
  refine ⟨hi.integral_prod_right,((integral_prod_symm f hi).symm.trans (integral_prod f hi)).trans ?_⟩
  simp only [f,laplace,Interp.Z]
end Paper3.Distinct
