module
public import SKPhysicalDual

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {m n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {r δ : ℝ}

theorem distant_integral (hg : 0 ≤ Γ) (hb : 0 < β) (K D : Kern) (g : Sample n)
    {S : Set (History n)} (mS : MeasurableSet S)
    (d : ∀ p ∈ S, 2*δ ≤ β^2/4 * ‖D-Qblock β p‖^2) :
    touched Γ β 1 0 (β^2/4) K D g ≤
      Real.exp (-(n*(2*δ))) * volumeZ Γ β 1 0 K g +
      ∫ p in Sᶜ, pathWeight β 1 0 K g p ∂freeLoops n Γ β := by
  let a := β^2/4
  let u := fun p => Real.exp (-(n*a*‖D‖^2)) *
    pathWeight β 1 (0-a) (shiftedMark a K D) g p
  have ui : Integrable u (freeLoops n Γ β) := (weight_int hg hb ..).const_mul _
  let v := pathWeight β 1 0 K g
  have vi : Integrable v (freeLoops n Γ β) := weight_int hg hb ..
  have vn : 0 ≤ v := fun _ => (Real.exp_pos _).le
  have e (p) : u p = v p * Real.exp (-(n*a*‖D-Qblock β p‖^2)) := square_completion ..
  rw [touched,volumeZ,← integral_const_mul,← integral_add_compl mS ui]
  apply add_le_add
  · refine le_trans (b:=Real.exp (-(n*(2*δ))) * ∫ p in S, v p ∂freeLoops n Γ β) ?_
      (mul_le_mul_of_nonneg_left (setIntegral_le_integral vi (Eventually.of_forall vn)) (Real.exp_pos _).le)
    rw [← integral_const_mul]
    apply setIntegral_mono_on ui.integrableOn (vi.integrableOn.const_mul _) mS
    intro p hp
    change u p ≤ _ * v p
    rw [e,mul_comm _ (v p)]
    apply mul_le_mul_of_nonneg_left _ (vn p)
    exact Real.exp_le_exp.mpr (neg_le_neg (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (d p hp) (Nat.cast_nonneg _)))
  · apply integral_mono ui.integrableOn vi.integrableOn
    intro p
    rw [e]
    exact mul_le_of_le_one_right (vn p) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (by unfold a;positivity)))

theorem distant_net (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (hr : 0 < r) (hd : 0 < δ)
    (ed : 2*δ = β^2/4*r^2) :
    ∃ s : Finset Kern, ∀ᶠ n in atTop, ∀ g : Sample n, ∀ D : Kern,
      (∀ J ∈ s, 10*r ≤ dist D J) →
      touched Γ β 1 0 (β^2/4) K D g ≤ Real.exp (-(n*δ)) * volumeZ Γ β 1 0 K g := by
  obtain ⟨s,A,_,u⟩ := strong_net hg hb hr (by positivity : 0 < 2*‖K‖+2*δ+1)
  refine ⟨s,?_⟩
  filter_upwards [eventually_gt_atTop 0,(volume_exp_zero zero_lt_one A).eventually
    (gt_mem_nhds zero_lt_one),(volume_exp_zero hd 2).eventually (gt_mem_nhds zero_lt_one)]
    with n hn e v
  intro g D h
  have w (p : History n) (hp : p ∈ onNet β r s n) :
      2*δ ≤ β^2/4 * ‖D-Qblock β p‖^2 := by
    obtain ⟨J,hJ,x⟩ := hp
    have y := (h J hJ).trans (dist_triangle D (Qblock β p) J)
    rw [dist_comm _ J,dist_eq_norm,dist_eq_norm] at y
    rw [ed]
    have a : r ≤ ‖D-Qblock β p‖ := by nlinarith
    gcongr
  have b : Real.exp (2*n*(‖K‖+|(0:ℝ)|)) *
      (gibbsLoops (energy g) Γ β).real (onNet β r s n)ᶜ ≤ Real.exp (-(n*(2*δ))) := by
    refine (mul_le_mul_of_nonneg_left (u n hn (energy g)) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm,← Real.exp_add,abs_zero,add_zero,
      show 2*n*‖K‖ + -(n*(2*‖K‖+2*δ+1)) = -(n*(1:ℝ)) + -(n*(2*δ)) by ring,Real.exp_add,← mul_assoc]
    exact mul_le_of_le_one_left (Real.exp_pos _).le e.le
  refine (distant_integral hg hb K D g (net_meas β r s n) w).trans ?_
  have j := (tilted_cut hg hb g K 0 (net_meas β r s n).compl).trans
    (mul_le_mul_of_nonneg_right b (volume_pos hg hb ..).le)
  refine (add_le_add le_rfl j).trans ?_
  rw [← two_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (volume_pos hg hb ..).le
  rw [show -(n*(2*δ)) = -(n*δ) + -(n*δ) by ring,Real.exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le v.le

-- REPORTS
end SK
end
end
#check SK.distant_integral
#print axioms SK.distant_integral
#check SK.distant_net
#print axioms SK.distant_net
