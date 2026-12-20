module
public import SKTSupportCells

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


def cutTime (t : ℝ) (z : ↥Band) (k : ℕ) :=
  t + (1-t)*(rounded k (timeMap t z)).val

def cutSigma (β t q : ℝ) := Real.sqrt (β^2 * (q-t))

theorem cut_clock (a : t < z.val) (k : ℕ) : cutTime t z k ∈ Set.Icc t z.val := by
  have p := a.trans_le z.property.2
  have v := time_eval p a.le
  have h : 0 ≤ (timeMap t z).val := by rw [v]; exact div_nonneg (by linarith) (by linarith)
  have u : t+(1-t)*(timeMap t z).val = z.val := by
    rw [v,mul_div_cancel₀ _ (by linarith : 1-t ≠ 0)]
    ring
  unfold cutTime
  refine ⟨le_add_of_nonneg_right (mul_nonneg (by linarith) ?_),?_⟩
  · change 0 ≤ level _ _
    unfold level; positivity
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mesh_error k h).1 (by linarith : 0 ≤ 1-t))) u.le

theorem cut_limit (a : t < z.val) : Tendsto (cutTime t z) atTop (𝓝 z.val) := by
  have p := a.trans_le z.property.2
  have v := time_eval p a.le
  have h : 0 ≤ (timeMap t z).val := by rw [v]; exact div_nonneg (by linarith) (by linarith)
  have e : Tendsto (fun k => (rounded k (timeMap t z)).val) atTop (𝓝 (timeMap t z).val) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun i => by rw [dist_comm,Real.dist_eq]; exact (mesh_error i h).2)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have u := (e.const_mul (1-t)).const_add t
  rw [v,mul_div_cancel₀ _ (by linarith : 1-t ≠ 0),add_sub_cancel] at u
  exact u

theorem backward_cut [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (a : AdmissibleTop hb D α z) (X : Kern) (p : t < z.val)
    (o : ∀ u ∈ Set.Ioo t z.val, u ∉ lawSupport α) (k : ℕ) :
    heatTower (slabMass (rescaledLaw t α) k) (treeSite (flowScale β t) k) (k+1)
      (terminalLog Γ β X 1) =
    massStep (lawMass α t) (cutSigma β t (cutTime t z k)) (terminalLog Γ β X (cutTime t z k)) := by
  apply clock_two_steps hg hb X (p.le.trans z.property.2) (law_mass_unit (α:=α) t).1
    (mesh_index_cap k (timeMap t z))
  · exact fun i h => slab_open_gap p o ((mesh_slice _ _ _).mp h)
  intro i h
  exact slab_full a (p.trans_le z.property.2) (lt_of_not_ge fun e =>
    (not_lt.mpr h.1) ((mesh_slice _ _ _).mpr e))

theorem terminal_time_lip (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q t y : ℝ) :
    |terminalLog Γ β X q y - terminalLog Γ β X t y| ≤ β^2/2 * |q-t| := by
  have := free_prob hg hb 1
  apply log_expo_lip (spin_bounded β X q y) (spin_bounded β X t y)
  intro p
  have h : timeMean β 0 p ^2 ≤ 1 := by
    simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) (mean_abs β 0 p) (n:=2)
  rw [show spinExp β X q y p - spinExp β X t y p = -(β^2/2*(q-t)*timeMean β 0 p^2)
    by unfold spinExp; ring,abs_neg,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ β^2/2),
      abs_of_nonneg (sq_nonneg (timeMean β (0 : Fin 1) p))]
  exact mul_le_of_le_one_right (by positivity) h

-- REPORTS
end SK
end
end
#check SK.cut_clock
#print axioms SK.cut_clock
#check SK.cut_limit
#print axioms SK.cut_limit
#check SK.backward_cut
#print axioms SK.backward_cut
#check SK.terminal_time_lip
#print axioms SK.terminal_time_lip
