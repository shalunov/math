module

public import Paper3.Support
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset
namespace Paper3.Thermo
open Interp
variable {n p : ℕ} {L Γ : ℝ}
variable {ι : Type} [Fintype ι] [Nonempty ι] {s : ℝ}

theorem finite_max {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ} (hF : Integrable F μ) (X : ι → Ω → ℝ) (C D : ℝ) (hs : 0 < s)
    (h : ∀ i, Integrable (fun w => Real.exp (s*X i w)) μ ∧
      (∫ w, Real.exp (s*X i w) ∂μ) ≤ Real.exp D)
    (hc : ∀ w, ∃ i, F w ≤ C + X i w) :
    s*((∫ w, F w ∂μ)-C) ≤ D + Real.log (Fintype.card ι) := by
  let K := D + Real.log (Fintype.card ι)
  have hi := integrable_finsetSum univ fun i _ => (h i).1
  have hu : (∫ w, ∑ i, Real.exp (s*X i w) ∂μ) ≤ Real.exp K := by
    rw [integral_finsetSum _ fun i _ => (h i).1]
    refine (sum_le_sum (s:=univ) (fun i _ => (h i).2)).trans_eq ?_
    unfold K
    rw [sum_const,card_univ,nsmul_eq_mul,Real.exp_add,Real.exp_log (by positivity),mul_comm]
  have hp (w : Ω) : s*F w + (1 - s*C - K) ≤ (∑ i, Real.exp (s*X i w)) / Real.exp K := by
    obtain ⟨i,hh⟩ := hc w
    apply le_trans _ (div_le_div_of_nonneg_right
      (single_le_sum (f:=fun i => Real.exp (s*X i w)) (fun _ _ => (Real.exp_pos _).le)
        (mem_univ i)) (Real.exp_pos K).le)
    rw [← Real.exp_sub]
    exact le_trans (by nlinarith) (Real.add_one_le_exp _)
  have hh := integral_mono ((hF.const_mul s).add (integrable_const (1-s*C-K)))
    (hi.div_const (Real.exp K)) hp
  simp only [Pi.add_apply] at hh
  rw [integral_add (hF.const_mul s) (integrable_const _),integral_const,probReal_univ,
    one_smul,integral_const_mul,integral_div] at hh
  change _ ≤ K
  linarith [hh.trans ((div_le_one (Real.exp_pos K)).mpr hu)]

def logC (ν : Measure Loop) (n p : ℕ) (L : ℝ) (g : Couplings n p) :=
  Real.log (correctedZ (law ν n) L g)

theorem centered_C (ν : Measure Loop) [IsFiniteMeasure ν] (hv : 0 < ν.real Set.univ)
    (hn : 0 < n) (p : ℕ) (hL : 0 ≤ L) (s : ℝ) :
    let X := fun g => logC ν n p L g - correctedLog ν p L n
    Integrable (fun g => Real.exp (s*X g)) (disorder n p) ∧
    (∫ g, Real.exp (s*X g) ∂disorder n p) ≤ Real.exp (n*s^2*L^2/2) := by
  have := tilt_fin (law ν n) (correction_B n p hL)
  have hh := restricted_mgf _ (tilt_pos _ (law_pos _ hv n) (correction_B n p hL)) hn p hL s
  simp only [logC,correctedLog,corrected_trace _ hL]
  exact hh

def Cover (p : ℕ) (L Γ ε : ℝ) (a : ι → Loop → ℝ) :=
  (∀ i, Safe p L Γ (a i)) ∧ ∀ n : ℕ, 0 < n → ∀ w : Paths n,
    ∃ i, actionCov p L w w / 2 ≤ total (a i) w + n*ε

variable {a : ι → Loop → ℝ} {ε : ℝ}
omit [Nonempty ι] in
theorem cover_Z (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) (ha : Cover p L Γ ε a)
    (hn : 0 < n) (g : Couplings n p) :
    Paper3.Z L Γ g ≤ Real.exp (n*ε) *
      ∑ i, correctedZ (law (tilt (bare L Γ) (a i)) n) L g := by
  have := bare_fin hL hΓ
  rw [feynman_kac g hL hΓ]
  have hi := fun i => tilted_int (bare L Γ) (ha.1 i).1 hL g
  simp_rw [show ∀ i, correctedZ (law (tilt (bare L Γ) (a i)) n) L g = _ from
    fun i => tilted_trace _ (ha.1 i).1 _ _]
  rw [← integral_finsetSum _ (fun i _ => hi i),← integral_const_mul]
  apply integral_mono (trace_leaf _ _ hL) ((integrable_finsetSum _ fun i _ => hi i).const_mul _)
  intro w
  obtain ⟨i,hh⟩ := ha.2 n hn w
  dsimp only
  rw [mul_sum]
  apply le_trans _ (single_le_sum (fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (mem_univ i))
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith
end Paper3.Thermo
