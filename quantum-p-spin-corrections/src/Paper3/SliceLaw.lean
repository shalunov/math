module

public import Paper3.Densities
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
def replaceAt (i : Fin n) (z : Paths n × Loop) := Function.update z.1 i z.2
theorem replace_meas (i : Fin n) : Measurable (replaceAt i) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases he : j=i
  · subst j; simp only [replaceAt,Function.update_self]; exact measurable_snd
  simp only [replaceAt,Function.update_of_ne he]; exact measurable_fst.eval

theorem replace_law (μ : Measure Loop) [IsProbabilityMeasure μ] (i : Fin n) :
    ((law μ n).prod μ).map (replaceAt i) = law μ n := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (replace_meas i) (MeasurableSet.univ_pi hs)]
  let B : Fin n → Set Loop := fun j => if j=i then Set.univ else s j
  have hp : replaceAt i ⁻¹' (Set.univ.pi s) = (Set.univ.pi B) ×ˢ s i := by
    ext z
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod,replaceAt]
    constructor
    · intro h
      refine ⟨fun j => ?_,by simpa using h i⟩
      by_cases he : j=i
      · simp [B,he]
      · simpa [B,he] using h j
    · rintro ⟨hx,hy⟩ j
      by_cases he : j=i
      · subst j; simpa using hy
      · simpa [B,he] using hx j
  rw [hp,Measure.prod_prod,Measure.pi_pi]
  rw [← prod_erase_mul univ (fun j => μ (B j)) (mem_univ i),
    ← prod_erase_mul univ (fun j => μ (s j)) (mem_univ i)]
  have h0 : μ (B i) = 1 := by simp [B]
  rw [h0,mul_one]
  congr 1
  apply prod_congr rfl
  intro j hj
  simp [B,(mem_erase.mp hj).1]

def slice (μ : Measure Loop) (E : Set (Paths n)) (i : Fin n) (x : Loop) :=
  ∫ w, E.indicator (fun _ => (1:ℝ)) (replaceAt i (w,x)) ∂law μ n

variable {E : Set (Paths n)}
theorem slice_nn (μ : Measure Loop) (E : Set (Paths n)) (i : Fin n) (x : Loop) :
    0 ≤ slice μ E i x := integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem slice_B (μ : Measure Loop) [IsProbabilityMeasure μ] (he : MeasurableSet E) (i : Fin n) :
    B (slice μ E i) := by
  have hm : Measurable (fun z => E.indicator (fun _ => (1:ℝ)) (replaceAt i z)) :=
    (measurable_const.indicator he).comp (replace_meas i)
  refine B.of_bound hm.stronglyMeasurable.integral_prod_left'.measurable (c:=1) ?_
  intro x
  have hh := norm_integral_le_of_norm_le_const (μ:=law μ n) (C:=(1:ℝ))
    (f:=fun w => E.indicator (fun _ => (1:ℝ)) (replaceAt i (w,x)))
    (ae_of_all _ fun _ => by unfold Set.indicator;split <;> norm_num)
  simpa only [slice,Real.norm_eq_abs,probReal_univ,mul_one] using hh

theorem slice_integral (he : MeasurableSet E) (i : Fin n) (hf : B f) :
    (∫ x, slice μ E i x * f x ∂μ) = ∫ w in E, f (w i) ∂law μ n := by
  let F := E.indicator (fun w => f (w i))
  have hm : Measurable F := (hf.meas.comp (measurable_pi_apply i)).indicator he
  have hi : Integrable (F ∘ replaceAt i) ((law μ n).prod μ) := by
    rw [← integrable_map_measure hm.aestronglyMeasurable (replace_meas i).aemeasurable,replace_law]
    obtain ⟨C,_,hC⟩ := hf.bd
    exact (B.int _ (B.of_bound (hf.meas.comp (measurable_pi_apply i)) fun _ => hC _)).indicator he
  rw [← integral_indicator he,← replace_law μ i,integral_map (replace_meas i).aemeasurable
    hm.aestronglyMeasurable,integral_prod_symm (fun z => F (replaceAt i z)) hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [slice,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : replaceAt i (w,x) ∈ E
  · simp only [F,Set.indicator_of_mem hw,one_mul]
    simp [replaceAt]
  simp only [F,Set.indicator_of_notMem hw,zero_mul]
end Paper3.Lap
