module
public import SKScore

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
theorem kj_deriv (β : ℝ) (J : Bonds n) (es : List (Pair n)) (p : History n)
    (e : Pair n) (t : ℝ) :
    HasDerivAt (fun u => kernelJet β (shiftJ J e u) es p)
      (kernelJet β (shiftJ J e t) (e::es) p) t := by
  simp only [kernelJet,shift_action,scores]
  have q := ((((hasDerivAt_id' t).mul_const (pathLog (edgeD e) β p)).const_add
    (pathLog (potential J) β p)).exp.mul_const (scores β p es)).ofReal_comp
  simpa only [one_mul,mul_assoc] using q

theorem kj_int {β : ℝ} (hb : 0 ≤ β) (J : Bonds n) (es : List (Pair n))
    (μ : Measure (History n)) [IsFiniteMeasure μ] : Integrable (kernelJet β J es) μ := by
  apply (integrable_const (Real.exp (β * sizeD (potential J)) *
    slotCost n β ^ es.length)).mono' (kj_meas β J es).aestronglyMeasurable
  exact Eventually.of_forall fun p => (kj_le hb J es p).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (act_le _ hb p)) (pow_nonneg (slot_nn _ hb) _))

def entryJet (Γ β : ℝ) (x y : Cube n) (es : List (Pair n)) (J : Bonds n) : ℂ :=
  ∫ p, kernelJet β J es p ∂openStart 0 Γ β x y

variable {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) (x y : Cube n) (es : List (Pair n)) (J : Bonds n)
include hg hb

theorem entry_zero : entryJet Γ β x y [] J = energyExp (ham (potential J) Γ) (-β) x y := by
  simpa only [entryJet,kernelJet,scores,mul_one] using tilt_entry (potential J) hg hb x y

theorem entry_bond_deriv (e : Pair n) :
    HasDerivAt (fun t => entryJet Γ β x y es (shiftJ J e t))
      (entryJet Γ β x y (e::es) J) 0 := by
  let μ := openStart 0 Γ β x y
  have : IsFiniteMeasure μ := open_finite 0 hg hb x y
  let C := Real.exp (β * sizeD (potential J) + slotCost n β) *
    slotCost n β ^ (e::es).length
  have q := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun t => kernelJet β (shiftJ J e t) es)
    (F' := fun t => kernelJet β (shiftJ J e t) (e::es))
    (x₀ := 0) (bound := fun _ => C) (Ioo_mem_nhds neg_one_lt_zero zero_lt_one)
    (Eventually.of_forall fun _ => (kj_meas _ _ _).aestronglyMeasurable)
    (kj_int hb _ _ μ) (kj_meas _ _ _).aestronglyMeasurable
    (Eventually.of_forall fun p t ht => (kj_le hb _ _ p).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
        rw [shift_action]
        refine add_le_add (act_le _ hb _) ((le_abs_self _).trans ?_)
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)).trans (score_cap hb _ _)))
        (pow_nonneg (slot_nn _ hb) _))) (integrable_const _)
    (Eventually.of_forall fun p t _ => kj_deriv _ _ _ _ _ _)
  rw [shift_zero] at q
  exact q.2

theorem entry_bound : ‖entryJet Γ β x y es J‖ ≤
    (energyExp (ham (potential J) Γ) (-β) x y).re * slotCost n β ^ es.length := by
  let μ := openStart 0 Γ β x y
  have : IsFiniteMeasure μ := open_finite 0 hg hb x y
  let f := fun p => Real.exp (pathLog (potential J) β p)
  have hi : Integrable f μ := (integrable_const (Real.exp (β * sizeD (potential J)))).mono'
    (pathLog_meas _ _).exp.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le];exact Real.exp_le_exp.mpr (act_le _ hb p))
  rw [← tilt_entry (potential J) hg hb x y,integral_complex_ofReal,Complex.ofReal_re,
    ← integral_mul_const]
  exact norm_integral_le_of_norm_le (hi.mul_const _) (Eventually.of_forall fun p => kj_le hb J es p)

-- REPORTS
end SK
end
end
#check SK.kj_deriv
#print axioms SK.kj_deriv
#check SK.kj_int
#print axioms SK.kj_int
#check SK.entry_zero
#print axioms SK.entry_zero
#check SK.entry_bond_deriv
#print axioms SK.entry_bond_deriv
#check SK.entry_bound
#print axioms SK.entry_bound
