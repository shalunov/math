module
public import SKScalarTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}
variable {V : History n → ℝ} {ι : Type} [Fintype ι]

theorem gain_loss (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (X : Kern) (v : Tame V) :
    ringFree Γ β X - fixedGain Γ β X V ≤ ∫ g, liveLoss Γ β X V g ∂disorder n := by
  rw [fixedGain,(conditional_loss hg hb hn X v).2]
  linarith [denominator_nonpos hg hb hn X v]

theorem gain_floor (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (X : Kern) (v : Tame V) :
    ringFree Γ β X - fixedGain Γ β X V ≤ β^2/2 := by
  apply (gain_loss hg hb hn X v).trans
  refine (integral_mono (conditional_loss hg hb hn X v).1 (integrable_const (β^2/2)) ?_).trans_eq
    (by simp)
  intro g
  have := marked_bath_prob hg hb X v g
  exact row_loss_cap hg hb hn X _

theorem loss_scale (β : ℝ) {e : ℝ} (p : 0 < e) :
    ∃ t : ℝ, 0 < t ∧ t^2 * Real.exp (3*β^2) + t^2 ≤ 2*t*e ∧ t^2*(β^2/2) ≤ e := by
  let f := fun t : ℝ => t*(Real.exp (3*β^2)+1)
  let d := fun t : ℝ => t^2*(β^2/2)
  have j : Continuous f := by unfold f;fun_prop
  have i : Continuous d := by unfold d;fun_prop
  have h := (j.continuousWithinAt (s:=Set.Ioi 0)).eventually
    (gt_mem_nhds (show f 0 < 2*e by simp [f,p]))
  have l := (i.continuousWithinAt (s:=Set.Ioi 0)).eventually
    (gt_mem_nhds (show d 0 < e by simpa [d]))
  obtain ⟨t,⟨a,b⟩,w⟩ := ((h.and l).and eventually_mem_nhdsWithin).exists
  have q : 0 < t := w
  exact ⟨t,q,by unfold f at a; nlinarith [mul_le_mul_of_nonneg_left a.le q.le],b.le⟩

theorem tested_floor (hg : 0 ≤ Γ) (hb : 0 < β) {e : ℝ} (p : 0 < e) :
    ∃ u : ℝ, 0 < u ∧ ∀ n : ℕ, 0 < n → ∀ X : Kern, ∀ V : History n → ℝ, Tame V →
      (disorder n).real {g | u ≤ rowTest Γ β X (markedBath Γ β X V g)} ≤ u →
      ringFree Γ β X - fixedGain Γ β X V ≤ e := by
  obtain ⟨t,q,l,b⟩ := loss_scale β (half_pos p)
  refine ⟨t^2,by positivity,?_⟩
  intro n hn X V v h
  let A := {g | t^2 ≤ rowTest Γ β X (markedBath Γ β X V g)}
  apply (gain_loss hg hb hn X v).trans
  have i := conditional_loss hg hb hn X v
  refine (mean_exception (S:=A) i.1 (half_pos p).le (C:=β^2/2) ?_ ?_).trans ?_
  rotate_left 2
  · exact (add_le_add le_rfl ((mul_le_mul_of_nonneg_right h (by positivity)).trans b)).trans_eq
      (add_halves _)
  · filter_upwards with g
    have := marked_bath_prob hg hb X v g
    exact row_loss_cap hg hb hn X _
  · intro g w
    have := marked_bath_prob hg hb X v g
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*t)
    have f : rowTest Γ β X (markedBath Γ β X V g) < t^2 := lt_of_not_ge w
    exact (row_test_loss hg hb hn X _ q).trans ((add_le_add le_rfl f.le).trans l)

-- REPORTS
end SK
end
end
#check SK.gain_loss
#print axioms SK.gain_loss
#check SK.gain_floor
#print axioms SK.gain_floor
#check SK.loss_scale
#print axioms SK.loss_scale
#check SK.tested_floor
#print axioms SK.tested_floor
