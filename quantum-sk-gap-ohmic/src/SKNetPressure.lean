module
public import SKPressureNet

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

theorem base_cut (hg : 0 ≤ Γ) (hb : 0 < β) (g : Sample n)
    {A : Set (History n)} (ha : MeasurableSet A) :
    (∫ p in A, pathWeight β 1 0 0 g p ∂freeLoops n Γ β) =
      volumeZ Γ β 1 0 0 g * (gibbsLoops (energy g) Γ β).real A := by
  have e := congrArg (fun m => ∫ p, A.indicator (1 : History n → ℝ) p ∂m) (physical_tilt hg hb g)
  have a := div_pos (partition_pos (basis (energy g) Γ) β)
    (partition_pos (basis (0 : Cube n → ℝ) Γ) β)
  rw [integral_withDensity_eq_integral_toReal_smul (expG_meas β g)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),integral_smul_measure,
    ENNReal.toReal_ofReal a.le,smul_eq_mul,free_partition,← marked_zero hg hb g,
    integral_indicator_one ha] at e
  rw [← integral_indicator ha]
  refine Eq.trans ?_ e
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases q : p ∈ A <;> simp [q,expG,pathWeight,markTerm,ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem tilted_cut (hg : 0 ≤ Γ) (hb : 0 < β) (g : Sample n) (K : Kern) (b : ℝ)
    {A : Set (History n)} (ha : MeasurableSet A) :
    (∫ p in A, pathWeight β 1 b K g p ∂freeLoops n Γ β) ≤
      Real.exp (2*n*(‖K‖+|b|)) * (gibbsLoops (energy g) Γ β).real A * volumeZ Γ β 1 b K g := by
  let L := n*(‖K‖+|b|)
  have c (p : History n) : |n * markTerm β b K p| ≤ L := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (n:ℝ))]
    exact mul_le_mul_of_nonneg_left (mark_bound ..) (Nat.cast_nonneg _)
  have v : volumeZ Γ β 1 0 0 g ≤ Real.exp L * volumeZ Γ β 1 b K g := by
    rw [volumeZ,volumeZ,← integral_const_mul]
    refine integral_mono (weight_int hg hb ..) ((weight_int hg hb ..).const_mul _) fun p => ?_
    change pathWeight _ _ _ _ _ _ ≤ Real.exp L * pathWeight _ _ _ _ _ _
    rw [pathWeight,pathWeight,← Real.exp_add,Real.exp_le_exp,show markTerm β 0 0 p = 0 by simp [markTerm]]
    linarith [(abs_le.mp (c p)).1]
  refine le_trans (b := Real.exp L * ∫ p in A, pathWeight β 1 0 0 g p ∂freeLoops n Γ β) ?_ ?_
  · rw [← integral_const_mul]
    apply integral_mono (weight_int hg hb ..).integrableOn ((weight_int hg hb ..).integrableOn.const_mul _)
    intro p
    change pathWeight _ _ _ _ _ _ ≤ Real.exp L * pathWeight _ _ _ _ _ _
    rw [pathWeight,pathWeight,← Real.exp_add,Real.exp_le_exp,show markTerm β 0 0 p = 0 by simp [markTerm]]
    linarith [(abs_le.mp (c p)).2]
  rw [base_cut hg hb g ha,show 2*n*(‖K‖+|b|) = L+L by unfold L;ring,Real.exp_add]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v measureReal_nonneg)
    (Real.exp_pos _).le).trans_eq (by ring)

theorem marked_cover (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset Kern, ∀ᶠ n in atTop, ∀ g : Sample n,
      volumeZ Γ β 1 0 K g ≤ 2 * (Real.exp (n*(β^2/4)*(9*r)^2) *
        ∑ D ∈ s, touched Γ β 1 0 (β^2/4) K D g) := by
  obtain ⟨s,A,_,hs⟩ := strong_net hg hb hr (by positivity : 0 < 2*‖K‖+1)
  refine ⟨s,?_⟩
  filter_upwards [eventually_gt_atTop 0,(volume_exp_zero zero_lt_one A).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn h
  intro g
  let S := onNet β r s n
  have m := net_meas β r s n
  have c := continuum_cover hg hb 1 0 (by positivity : 0 ≤ β^2/4) K g
    (fun D : s => D.1) (δ := (9*r)^2) m (fun p e => by
      obtain ⟨D,hD,u⟩ := e
      exact ⟨⟨D,hD⟩,u⟩)
  erw [Finset.sum_attach s (fun D => touched Γ β 1 0 (β^2/4) K D g)] at c
  have b : Real.exp (2*n*(‖K‖+|(0:ℝ)|)) * (gibbsLoops (energy g) Γ β).real Sᶜ ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left (hs n hn (energy g)) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm,← Real.exp_add,abs_zero,add_zero,
      show 2*n*‖K‖ + -(n*(2*‖K‖+1)) = -(n*(1:ℝ)) by ring]
    exact h.le
  have z := (tilted_cut hg hb g K 0 m.compl).trans
    (mul_le_mul_of_nonneg_right b (volume_pos hg hb ..).le)
  have j := integral_add_compl m (weight_int hg hb 1 0 K g)
  change _ + _ = volumeZ Γ β 1 0 K g at j
  linarith

-- REPORTS
end SK
end
end
#check SK.base_cut
#print axioms SK.base_cut
#check SK.tilted_cut
#print axioms SK.tilted_cut
#check SK.marked_cover
#print axioms SK.marked_cover
