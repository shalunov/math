module
public import SKClockCone

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β : ℝ} {F : Kern → ℝ} {K D : Kern}

theorem polar_recession (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (a : ∀ n, ∀ p : History n, 0 ≤ inner ℝ K (Qblock β p)) {t : ℝ} (ht : 0 ≤ t) :
    F ((-t) • K) ≤ F 0 := by
  apply le_of_tendsto_of_tendsto' (h _) (h 0)
  intro n
  apply integral_mono (pressure_int hg hb ..) (pressure_int hg hb ..)
  intro g
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [← zero_add (Real.log (volumeZ Γ β 1 (-(1^2*β^2/4)) 0 g))]
  have q := compare_log hg hb 1 (-(1^2*β^2/4)) (K:=(-t) • K) (J:=0) (g:=g) (h:=g) (B:=0)
  apply q
  intro p
  rw [zero_add]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold markTerm
  rw [real_inner_smul_left,inner_zero_left]
  exact add_le_add (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (a n p)) le_rfl

theorem dual_polar (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (a : ∀ n, ∀ p : History n, 0 ≤ inner ℝ K (Qblock β p)) (d : effDom F) :
    0 ≤ inner ℝ K d.val := by
  by_contra! l
  obtain ⟨B,u⟩ := d.property
  have v : inner ℝ (0:Kern) d.val - F 0 ≤ B := u (Set.mem_range_self 0)
  rw [inner_zero_left] at v
  let t := (B+F 0+1) / (-inner ℝ K d.val)
  have w : 0 < t := div_pos (by linarith) (by linarith)
  have b : inner ℝ ((-t) • K) d.val - F ((-t) • K) ≤ B := u (Set.mem_range_self _)
  rw [real_inner_smul_left,neg_mul,← mul_neg,show t * -inner ℝ K d.val = B+F 0+1 from
    div_mul_cancel₀ _ (by linarith : -inner ℝ K d.val ≠ 0)] at b
  linarith [polar_recession hg hb h a w.le]

theorem effective_positive (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (d : effDom F) : positiveClock d.val := by
  have e (u v : ClockVector) : inner ℝ (clockRank u v) d.val ≤ inner ℝ (clockRank v u) d.val := by
    rw [← sub_nonneg,← inner_sub_left]
    apply dual_polar hg hb h _ d
    intro n p
    rw [inner_sub_left,(positive_diagonal β p).1,sub_self]
  exact ⟨fun u v => le_antisymm (e u v) (e v u),
    fun u => dual_polar hg hb h (fun _ p => (positive_diagonal β p).2 u) d⟩

theorem dual_contact_back (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (d : effDom F) (a : dual (effDom F) (conj F) K (β^2/4) d = envelope β F K) :
    contactValue β F K d.val = envelope β F K ∧
    F (shiftedMark (β^2/4) K d.val) + conj F d =
      inner ℝ (shiftedMark (β^2/4) K d.val) d.val :=
  SKPressureContact.touch _ _ F K _ _
    (fun x => (microscopic_biconjugate hg hb h x).isLUB) (by positivity)
    (fun z => (physical_dual_sup hg hb h K).1 (Set.mem_range_self z)) d a

def positiveTrial (β : ℝ) (F : Kern → ℝ) (K U : Kern) := F (K+U) - ‖U‖^2 / β^2

theorem trial_scale (hb : 0 < β) (F : Kern → ℝ) (K D : Kern) :
    positiveTrial β F K ((2*(β^2/4)) • D) = contactValue β F K D := by
  rw [positiveTrial,contactValue,shiftedMark,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  congr 1
  field_simp
  ring

theorem cone_max (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F)
    (K : Kern) : IsGreatest (positiveTrial β F K '' {U | positiveClock U}) (envelope β F K) := by
  obtain ⟨D,e⟩ := all_marks_attain hg hb h K
  obtain ⟨d,rfl,_⟩ := (physical_dual_contact hg hb h e).1
  constructor
  · exact ⟨_,cone_smul (by positivity) (effective_positive hg hb h d),(trial_scale hb ..).trans e⟩
  rintro _ ⟨U,_,rfl⟩
  let D := (2*(β^2/4))⁻¹ • U
  have w := trial_scale hb F K D
  rw [show (2*(β^2/4)) • D = U from smul_inv_smul₀ (by positivity) _] at w
  rw [w]
  exact le_ciSup (contact_bdd hg hb h K) D

-- REPORTS
end SK
end
end
#check SK.polar_recession
#print axioms SK.polar_recession
#check SK.dual_polar
#print axioms SK.dual_polar
#check SK.effective_positive
#print axioms SK.effective_positive
#check SK.dual_contact_back
#print axioms SK.dual_contact_back
#check SK.trial_scale
#print axioms SK.trial_scale
#check SK.cone_max
#print axioms SK.cone_max
