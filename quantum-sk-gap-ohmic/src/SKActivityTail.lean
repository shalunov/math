module
public import SKIntervalActivity

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

variable (d : Cube n → ℝ) {Γ β ℓ u : ℝ} {I : Set ℝ}
  (hg : 0 ≤ Γ) (hb : 0 < β) (h : PhysicalArc β I ℓ)
def tooMany (n : ℕ) (I : Set ℝ) (r : ℝ) := {p : History n | n*r < (Jumps I p:ℝ)}

theorem many_meas (n : ℕ) (hi : MeasurableSet I) (r : ℝ) :
    MeasurableSet (tooMany n I r) :=
  measurableSet_lt measurable_const ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (jumps_meas hi))

include hg hb h
theorem exp_tail (hu : 0 ≤ u) (B : ℝ) :
    (∫ p in {p : History n | B < (Jumps I p:ℝ)}, Real.exp (u * Jumps I p) ∂gibbsLoops d Γ β) ≤
      Real.exp (-B) * Real.exp (n*Γ*ℓ*(Real.exp (u+1)-1)) := by
  have m : MeasurableSet {p : History n | B < (Jumps I p:ℝ)} :=
    measurableSet_lt measurable_const ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (jumps_meas h.1))
  rw [←integral_indicator m]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (physical_activity d hg hb h
    (show 0 ≤ u+1 by linarith)) (Real.exp_pos (-B)).le)
  rw [←integral_const_mul]
  refine integral_mono ((interval_mgf d hg h u).1.indicator m)
    ((interval_mgf d hg h (u+1)).1.const_mul _) (fun p => ?_)
  rw [←Real.exp_add]
  by_cases k : B < (Jumps I p:ℝ)
  · rw [indicator_of_mem (show p ∈ {q : History n | B < (Jumps I q:ℝ)} from k)]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [indicator_of_notMem (show p ∉ {q : History n | B < (Jumps I q:ℝ)} from k)];exact (Real.exp_pos _).le

theorem chernoff (hu : 0 ≤ u) (η : ℝ) :
    (gibbsLoops d Γ β).real (tooMany n I (Γ*ℓ+η)) ≤
      Real.exp (n * (Γ*ℓ*(Real.exp u-1-u)-u*η)) := by
  have := gibbs_probability d hg hb.le
  let r := Γ*ℓ+η
  have hm := many_meas n h.1 r
  have g : (gibbsLoops d Γ β).real (tooMany n I r) * Real.exp (u*(n*r)) ≤
      Real.exp (n*Γ*ℓ*(Real.exp u - 1)) := by
    rw [←smul_eq_mul,←integral_indicator_const _ hm]
    refine (integral_mono ((integrable_const _).indicator hm) (interval_mgf d hg h u).1
      (fun p => ?_)).trans (physical_activity d hg hb h hu)
    by_cases e : p ∈ tooMany n I r
    · rw [indicator_of_mem e];exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_of_lt e) hu)
    rw [indicator_of_notMem e];exact (Real.exp_pos _).le
  apply le_of_mul_le_mul_right _ (Real.exp_pos (u*(n*r)))
  rw [←Real.exp_add]
  exact g.trans_eq (by unfold r;congr 1;ring)

omit h in
theorem activity_speed (ℓ η : ℝ) (he : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (d : Cube n → ℝ) (I : Set ℝ), PhysicalArc β I ℓ →
      (gibbsLoops d Γ β).real (tooMany n I (Γ*ℓ+η)) ≤ Real.exp (-(n*c)) := by
  obtain ⟨u,hu,hr⟩ := pick_rate (b := Γ*ℓ) he
  refine ⟨u*(Γ*ℓ+η)-Γ*ℓ*(Real.exp u-1),sub_pos.mpr hr,fun n d I hi =>
    (chernoff d hg hb hi hu.le η).trans_eq ?_⟩
  congr 1;ring

-- REPORTS
end SK
end
end
#check SK.many_meas
#print axioms SK.many_meas
#check SK.exp_tail
#print axioms SK.exp_tail
#check SK.chernoff
#print axioms SK.chernoff
#check SK.activity_speed
#print axioms SK.activity_speed
