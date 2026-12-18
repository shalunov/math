module

public import Paper3.Fekete
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset
namespace Paper3.Thermo
open Interp
variable {n p : ℕ} {L Γ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℝ}
def tilt (μ : Measure Ω) (f : Ω → ℝ) := μ.withDensity fun w => ENNReal.ofReal (Real.exp (f w))

theorem tilt_apply (μ : Measure Ω) [IsFiniteMeasure μ] (hf : B f) {s : Set Ω}
    (hs : MeasurableSet s) :
    tilt μ f s = ENNReal.ofReal (∫ w in s, Real.exp (f w) ∂μ) := by
  rw [tilt,withDensity_apply _ hs,ofReal_integral_eq_lintegral_ofReal
    (hf.es.int (μ.restrict s)) (ae_of_all _ fun w => (Real.exp_pos _).le)]

theorem tilt_fin (μ : Measure Ω) [IsFiniteMeasure μ] (hf : B f) : IsFiniteMeasure (tilt μ f) :=
  ⟨by rw [tilt_apply μ hf MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
theorem tilt_mass (μ : Measure Ω) [IsFiniteMeasure μ] (hf : B f) :
    (tilt μ f).real Set.univ = Interp.Z μ f := by
  rw [Measure.real,tilt_apply μ hf MeasurableSet.univ,Measure.restrict_univ,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)]; rfl
theorem tilt_pos (μ : Measure Ω) [IsFiniteMeasure μ] (hm : 0 < μ.real Set.univ) (hf : B f) :
    0 < (tilt μ f).real Set.univ := by rw [tilt_mass μ hf]; exact positive μ hm hf
theorem tilt_integral (μ : Measure Ω) (hf : B f) (g : Ω → ℝ) :
    (∫ w, g w ∂tilt μ f) = ∫ w, Real.exp (f w) * g w ∂μ := by
  rw [tilt,integral_withDensity_eq_integral_toReal_smul hf.meas.exp.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal, (Real.exp_pos _).le]

def total (a : Loop → ℝ) (w : Paths n) := ∑ i, a (w i)
variable {a : Loop → ℝ}

theorem total_B (ha : B a) (n : ℕ) : B (fun w : Paths n => total a w) := by
  obtain ⟨k,_,hk⟩ := ha.bd
  exact B.sum (F:=fun (i : Fin n) (w : Paths n) => a (w i)) fun i =>
    B.of_bound (ha.meas.comp (measurable_pi_apply i)) fun w => hk _

theorem law_tilt (ν : Measure Loop) [IsFiniteMeasure ν] (ha : B a) (n : ℕ) :
    law (tilt ν a) n = tilt (law ν n) (total a) := by
  have := tilt_fin ν ha
  apply Measure.pi_eq
  intro s hs
  rw [tilt_apply _ (total_B ha n) (MeasurableSet.univ_pi hs)]
  unfold law total
  rw [Measure.restrict_pi_pi]
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => fun w => Real.exp (a w)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le)]
  exact prod_congr rfl fun i _ => (tilt_apply ν ha (hs i)).symm

theorem correction_B (n p : ℕ) (hL : 0 ≤ L) :
    B (fun w : Paths n => -(actionCov p L w w/2)) := by
  apply B.of_bound (((diagonal_meas n p L).div_const 2).neg) (c:=(n:ℝ)/4*L^2)
  intro w
  rw [Pi.neg_apply,abs_neg,abs_of_nonneg (div_nonneg (cov_bounds p hL w).1 (by norm_num))]
  linarith [(cov_bounds p hL w).2]

theorem corrected_trace (μ : Measure (Paths n)) (hL : 0 ≤ L) (g : Couplings n p) :
    correctedZ μ L g = pathTrace (tilt μ (fun w => -(actionCov p L w w/2))) L g := by
  unfold pathTrace
  rw [tilt_integral _ (correction_B n p hL)]
  simp only [correctedZ,correctedPair,← Real.exp_add,sub_eq_add_neg,add_comm]

theorem tilted_trace (ν : Measure Loop) [IsFiniteMeasure ν] (ha : B a) (L : ℝ) (g : Couplings n p) :
    correctedZ (law (tilt ν a) n) L g =
    ∫ w, Real.exp (action L g w - actionCov p L w w/2 + total a w) ∂law ν n := by
  rw [law_tilt ν ha,correctedZ,tilt_integral _ (total_B ha n)]
  simp only [correctedPair,← Real.exp_add,add_comm]
end Paper3.Thermo
