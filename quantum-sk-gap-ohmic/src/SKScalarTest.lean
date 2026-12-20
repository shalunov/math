module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import SKBathException

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

theorem row_test_pair (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (X : Kern)
    (μ : Measure (History n)) [IsProbabilityMeasure μ] {u : ℝ} (p : 0 < u) :
    rowTest Γ β X μ ≤ Real.exp (β^2*(2*u)) - 1 +
      ((μ.prod μ).real (nonstaticEvent β u n)+(μ.prod μ).real (scalarEvent β u n)) *
      Real.exp (β^2) := by
  have := ring_prob hg hb X
  let B := nonstaticEvent β u n ∪ scalarEvent β u n
  have s : MeasurableSet B := (nonstatic_event_meas ..).union
    (measurableSet_le measurable_const (static_tame β n).1.abs)
  let ν := μ.prod (ringLaw Γ β X)
  let f : Duo n 1 × Duo n 1 → Replicas n := Prod.map Prod.fst Prod.fst
  have m := fst_pair_law μ (ringLaw Γ β X)
  have e : (ν.prod ν).real (f ⁻¹' B) = (μ.prod μ).real B := by
    unfold Measure.real
    rw [← Measure.map_apply m.measurable s,m.map_eq]
  refine (row_bad_bound (μ:=ν) (t:=β^2*(2*u)) (S:=f ⁻¹' B) (row_tame β)
    (fun p q => (le_abs_self _).trans (row_cap hn β p q)) ?_).trans ?_
  · intro z w
    have h : nonstaticSq β (f z) ≤ u^2 := le_of_not_gt (fun t => w (Or.inl t))
    have a : |staticCoord β (f z)| < u := lt_of_not_ge (fun t => w (Or.inr t))
    rw [static_identity] at h
    have c : ‖Rblock β (f z).1 (f z).2‖ ≤ 2*u := by
      nlinarith [(sq_abs (staticCoord β (f z))),sq_nonneg (staticCoord β (f z)),
        pow_le_pow_left₀ (abs_nonneg _) a.le 2]
    exact (le_abs_self _).trans ((row_pair_cap hn β z.1 z.2).trans
      (mul_le_mul_of_nonneg_left c (sq_nonneg _)))
  · rw [e]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (measureReal_union_le ..)
      (Real.exp_pos _).le)

theorem scalar_test_scale (β : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ Real.exp (β^2*(2*u))-1 + (u+u)*Real.exp (β^2) < ε := by
  let f := fun u : ℝ => Real.exp (β^2*(2*u))-1 + (u+u)*Real.exp (β^2)
  have j : Continuous f := by unfold f;fun_prop
  have c : f 0 < ε := by simpa [f]
  have h := (j.continuousWithinAt (s:=Set.Ioi 0)).eventually (gt_mem_nhds c)
  obtain ⟨u,p,t⟩ := (h.and eventually_mem_nhdsWithin).exists
  exact ⟨u,t,p⟩

theorem scalar_test_small (hg : 0 ≤ Γ) (hb : 0 < β) {ε : ℝ} (e : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ n : ℕ, 0 < n → ∀ X : Kern, ∀ μ : Measure (History n),
    IsProbabilityMeasure μ → (μ.prod μ).real (nonstaticEvent β u n) ≤ u →
      (μ.prod μ).real (scalarEvent β u n) ≤ u → rowTest Γ β X μ < ε := by
  obtain ⟨u,p,t⟩ := scalar_test_scale β e
  exact ⟨u,p,fun n hn X μ _ s d => (row_test_pair hg hb hn X μ p).trans_lt
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add s d)
      (Real.exp_pos _).le)).trans_lt t)⟩

-- REPORTS
end SK
end
end
#check SK.row_test_pair
#print axioms SK.row_test_pair
#check SK.scalar_test_scale
#print axioms SK.scalar_test_scale
#check SK.scalar_test_small
#print axioms SK.scalar_test_small
