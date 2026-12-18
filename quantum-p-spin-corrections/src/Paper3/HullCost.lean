module

public import Paper3.EvenTests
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
variable {E : Set (Paths n)}

theorem Cond.even_integral (a : Cond μ E h) (hs : Symmetric μ)
    (he : reverseAll ⁻¹' E = E) (hf : B f) :
    (∫ x, evenPart f x ∂changeLaw μ h) = ∫ x, f x ∂changeLaw μ h := by
  have hm : MeasurePreserving reverseAll (law μ n) (law μ n) := by
    have hh : reverseAll (n:=n) = turns (fun _ => false) := by
      funext w i; rfl
    rw [hh]
    exact turns_law hs _
  have ht := setIntegral_map (μ:=law μ n) a.meas
    (total_B hf n).meas.aestronglyMeasurable hm.measurable.aemeasurable
  rw [he,hm.map_eq] at ht
  have hi := ((total_B hf n).int (law μ n)).integrableOn (s:=E)
  have hj : IntegrableOn (fun w => total f (reverseAll w)) E (law μ n) :=
    ((total_B (a:=f ∘ reflect) ⟨hf.meas.comp flip_meas,
      by obtain ⟨b,hb,hb'⟩ := hf.bd;exact ⟨b,hb,fun _ => hb' _⟩⟩ n).int _).integrableOn
  rw [a.den.change,a.den.change]
  have hn := a.size
  apply mul_left_cancel₀ (show (law μ n).real E * n ≠ 0 from
    (mul_pos a.pos (by positivity)).ne')
  rw [← a.identity _ (even_B hf),← a.identity _ hf]
  simp only [total_even]
  rw [integral_div,integral_add hi hj,← ht]
  ring

theorem Cond.hull_fits (a : Cond μ E h) (hs : Symmetric μ)
    (he : reverseAll ⁻¹' E = E) (hr : δ < r) (hb : E ⊆ hull (blBall μ code δ n)) :
    Fits μ (changeLaw μ h) r := by
  have := a.den.prob
  refine ⟨δ,hr,fun f hf => ?_⟩
  have hc : B (f ∘ code) := B.of_bound (hf.2.continuous.measurable.comp code_meas) fun _ => hf.1 _
  rw [avg,probReal_univ,div_one,← a.even_integral hs he hc]
  exact a.deviation (even_B hc) (fun _ hw => hull_test hs hf (hb hw))

theorem hull_inner (μ : Measure Loop) [IsProbabilityMeasure μ] (p : ℕ) (hβ : 0 ≤ β)
    (r : ℝ) (n : ℕ) {b : ℝ} (h : ∀ u, u < r → integralZ μ p β (hull (blBall μ code u n)) ≤ b) :
    integralZ μ p β (hull (blBall μ code r n)) ≤ b := by
  let R (j : ℕ) := r - 1/(j+1:ℝ)
  let A j := hull (blBall μ code (R j) n)
  have ha : Monotone A := by
    intro i j hij w hw
    obtain ⟨s,u,hu,hh⟩ := hw
    exact ⟨s,u,hu.trans_le (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hij) 1)) _),hh⟩
  have ht : Tendsto R atTop (𝓝 r) := by
    simpa [R] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_sub r
  have hu : ⋃ j, A j = hull (blBall μ code r n) := by
    ext w
    constructor
    · intro hw
      obtain ⟨j,s,u,he,hg⟩ := Set.mem_iUnion.mp hw
      exact ⟨s,u,he.trans_le (sub_le_self _ (by positivity)),hg⟩
    rintro ⟨s,u,he,hg⟩
    obtain ⟨j,hj⟩ := (ht.eventually_const_lt he).exists
    exact Set.mem_iUnion.mpr ⟨j,s,u,hj,hg⟩
  have hh := tendsto_setIntegral_of_monotone (fun j => hull_meas (bl_meas μ code_meas (R j) n)) ha
    ((weight_B n p hβ).int (law μ n)).integrableOn
  rw [hu] at hh
  exact le_of_tendsto hh (Eventually.of_forall fun j => h (R j) (sub_lt_self _ (by positivity)))
end Paper3.Lap
