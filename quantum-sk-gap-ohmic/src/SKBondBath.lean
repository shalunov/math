module
public import SKBondOut

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

theorem padded_weight (β l a : ℝ) (X : Kern) (J : Bonds n) (p : History n) :
    pathWeight β l a X (padBonds J) p =
      Real.exp (l*(∫ u, -β*potential J (spinPath p (β*u)) ∂clock) + n*markTerm β a X p) := by
  rw [pathWeight,action_integral,pad_energy]

theorem loss_offset (hg : 0 ≤ Γ) (hb : 0 < β) (K D : Kern) (g : Sample n) :
    touchLoss Γ β K D (padBonds (fun i => coupling i g)) = touchLoss Γ β K D g := by
  have e (b : ℝ) (X : Kern) : Real.log (volumeZ Γ β 1 b X g) =
      1*(-β * offset g) + Real.log (volumeZ Γ β 1 b X (padBonds (fun i => coupling i g))) := by
    rw [offset_volume Γ β 1 b X g,← pad_z,
      Real.log_mul (Real.exp_pos _).ne' (volume_pos hg hb ..).ne',Real.log_exp]
  simp only [touchLoss,contactValue,samplePressure,e]
  ring

theorem bond_ratio_rate (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) K) (hd : 0 < δ) :
    ∀ᶠ n in atTop, (bondLaw n).real (padBonds ⁻¹' badRatio Γ β δ K D n) ≤
      Real.exp (-(n*(δ^2/(32*β^2)))) := by
  filter_upwards [contact_rate hg hb d hd] with n h
  have m : MeasurableSet (badRatio Γ β δ K D n) :=
    measurableSet_le measurable_const (loss_meas hg hb K D n)
  rw [Measure.real,← original_law,Measure.map_apply (measurable_pi_lambda _ coupling_meas)
    ((pad_meas n) m)]
  have e : (fun g => fun i => coupling i g) ⁻¹' (padBonds ⁻¹' badRatio Γ β δ K D n) =
      badRatio Γ β δ K D n := by
    ext g
    change δ ≤ touchLoss Γ β K D (padBonds (fun i => coupling i g)) ↔ δ ≤ touchLoss Γ β K D g
    rw [loss_offset hg hb]
  rw [e]
  exact h

theorem bond_exception (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) K) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, (bondLaw n).real (padBonds ⁻¹' badBath Γ β r K D n) ≤
      Real.exp (-(n*c)) := by
  let m := min (r^2/(32*β^2)) 1
  have h : 0 < m := by unfold m;positivity
  obtain ⟨c,j,z⟩ := four_absorb (neg_lt_zero.mpr h)
  refine ⟨c,j,?_⟩
  filter_upwards [eventually_gt_atTop 0,bond_ratio_rate hg hb d hr,z] with n hn a b
  rw [mul_zero,Real.exp_zero,one_mul,mul_comm c,mul_neg] at b
  rw [badBath,Set.preimage_union]
  refine (measureReal_union_le _ _).trans ((add_le_add a (bond_out_le hn)).trans (le_trans ?_ b))
  have l := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (show m ≤ r^2/(32*β^2) from min_le_left ..) (Nat.cast_nonneg n)))
  have u := Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_right
    (Nat.cast_nonneg n) (show m ≤ 1 from min_le_right ..)))
  linarith [Real.exp_pos (-(n*m))]

-- REPORTS
end SK
end
end
#check SK.padded_weight
#print axioms SK.padded_weight
#check SK.loss_offset
#print axioms SK.loss_offset
#check SK.bond_ratio_rate
#print axioms SK.bond_ratio_rate
#check SK.bond_exception
#print axioms SK.bond_exception
