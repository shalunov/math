module
public import SKWickProduct
public import SKJointCov

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {m n : ℕ} {β Γ : ℝ}

def localMark (β : ℝ) (K : Kern) (p : History n) := n * inner ℝ K (Qblock β p)
def siteLoad (β : ℝ) (i : Bond n) (p : History n) := clockCoeff β p i

theorem local_tilt_tame (β : ℝ) (K : Kern) (n : ℕ) : Tame (localMark (n:=n) β K) := by
  refine ⟨measurable_const.mul (test_meas _ _ _),n * ‖K‖,fun p => ?_⟩
  rw [localMark,abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) (cross_unit ..))) (Nat.cast_nonneg _)

theorem bounded_coeff (β : ℝ) {x : Rail n} (hx : Measurable x) (i : Bond n) :
    |coeff clock β x i| ≤ |β / Real.sqrt (2*n)| := by
  refine (abs_integral_le_integral_abs ..).trans
    ((integral_mono (coeff_int clock β hx i).abs (integrable_const |β / Real.sqrt (2*n)|)
    (fun t => ?_)).trans_eq (by simp))
  simp only [fieldCoeff,bond,s,abs_mul]
  split_ifs <;> simp

theorem site_tame (β : ℝ) (i : Bond n) : Tame (siteLoad β i) :=
  ⟨coeff_meas _ _,|β / Real.sqrt (2*n)|,fun p => bounded_coeff β (time_path p β) i⟩

theorem together_tame (β : ℝ) (i : Bond (m+n)) :
    Tame (fun p : Duo m n => together β p i) :=
  ⟨(rails_m _ _).comp (stitch_m β),|β / Real.sqrt (2*(m+n:ℕ))|,
    fun p => bounded_coeff β (unrollRail_m (stitch β p)) i⟩

theorem full_score_exact (hn : 0 < n) (β : ℝ) (K : Kern) (g : Sample n) (p : History n) :
    gScore (localMark β K) (siteLoad β) 1 (renorm 1) g p =
    1 * Gaction β g p + n * markTerm β (-(1^2 * β^2 / 4)) K p := by
  simp only [gScore,renorm,localMark,siteLoad,Pi.one_apply,one_mul,Finset.sum_add_distrib,
    Gaction,linear,markTerm,Qblock]
  rw [← Finset.mul_sum,clockCoeff_product hn]
  rw [show (∑ i, g i * clockCoeff β p i) = ∑ i, clockCoeff β p i * g i from
    sum_congr rfl fun _ _ => mul_comm ..]
  ring

theorem total_wick (hn : 0 < n) (Γ β : ℝ) (K : Kern) :
    totalW Γ β K n = wickValue (freeLoops n Γ β) (localMark β K) (siteLoad β) := by
  unfold totalW correctedPressure quenched samplePressure wickValue gValue gLog expoZ
  rw [integral_div,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  simp_rw [full_score_exact hn]
  rfl

theorem total_rail (hn : 0 < n) (Γ : ℝ) (hb : 0 < β) (K : Kern) :
    totalW Γ β K n = wickValue ((freeLoops n Γ β).map (rail β))
      (railMark K) (fun i x => rails β x i) := by
  rw [total_wick hn,wick_push _ _ (railMark_m K n) (rails_m β) (rail_m β)]
  simp_rw [railMark_eq hb.le,rails_eq hb.le]
  rfl

-- REPORTS
end SK
end
end
#check SK.local_tilt_tame
#print axioms SK.local_tilt_tame
#check SK.bounded_coeff
#print axioms SK.bounded_coeff
#check SK.site_tame
#print axioms SK.site_tame
#check SK.together_tame
#print axioms SK.together_tame
#check SK.full_score_exact
#print axioms SK.full_score_exact
#check SK.total_wick
#print axioms SK.total_wick
#check SK.total_rail
#print axioms SK.total_rail
