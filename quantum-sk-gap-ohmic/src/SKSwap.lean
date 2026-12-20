module
public import SKSupport

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
variable {Γ β : ℝ} {S T R : Finset (Fin n)} {ps qs rs : List (Pair n)}
    {A B U V : Mat (Cube n)}

theorem assignment_nn (n p v : ℕ) : 0 ≤ assignmentScale n p v := by
  unfold assignmentScale;positivity

theorem history_bound (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β)
    (ha : stringUnit A) (h : rooted S ps) :
    assignmentScale n ps.length (freshSites S ps) * ‖gaussianWord Γ β A ps‖ ≤
      ps.length.factorial * (orderCost β ps.length / n) + orderCost β ps.length := by
  obtain ⟨z,u,w⟩ := sk_forest hn hg hb ha h
  have l := mul_le_mul_of_nonneg_left (norm_add_le (gaussianWord Γ β A ps - z) z)
    (assignment_nn n ps.length (freshSites S ps))
  rw [sub_add_cancel,mul_add] at l
  refine l.trans (add_le_add w ?_)
  rcases u with rfl|⟨_,ss,r,m,c,rfl⟩
  · rw [norm_zero,mul_zero];unfold orderCost;positivity
  · have b := leaf_bound hn hg hb ha m (δ := 0) (v := freshSites S ps) c.le
    rw [pow_zero,div_one] at b
    exact b.trans (order_cost_mono hb (by have := (leaf_counts m).1;omega))

theorem lost_history (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β)
    (ha : stringUnit A) (h : rooted S ps) (m : ¬ growing S ps) :
    assignmentScale n ps.length (freshSites S ps) * ‖gaussianWord Γ β A ps‖ ≤
      ps.length.factorial * (orderCost β ps.length / n) := by
  obtain ⟨z,u,w⟩ := sk_forest hn hg hb ha h
  rw [u.resolve_right (fun t => m t.1),sub_zero] at w
  exact w

/-- The same labeled history on each side. The exterior strings can overlap either block. -/
theorem history_swap (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β)
    (h : rooted S ps) (ht : T ⊆ S) (hr : R ⊆ S) (hd : Disjoint T R)
    (hq : qs ⊆ ps) (hs : rs ⊆ ps) (hu : rooted T qs) (hv : rooted R rs)
    (ha : Supported (reached T qs) A) (hc : Supported (reached R rs) B)
    (hU : stringUnit U) (hV : stringUnit V) :
    assignmentScale n ps.length (freshSites S ps) *
      ‖gaussianWord Γ β (U*(A*B)*V) ps - gaussianWord Γ β (U*(B*A)*V) ps‖ ≤
        2 * (ps.length.factorial * (orderCost β ps.length / n)) := by
  by_cases g : growing S ps
  · have c := disjoint_comm (separate_blocks g ht hr hd hq hs hu hv) ha hc
    rw [c.eq,sub_self,norm_zero,mul_zero]
    unfold orderCost;positivity
  · have a := support_string ha
    have b := support_string hc
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (assignment_nn _ _ _)).trans ?_
    rw [mul_add,two_mul]
    exact add_le_add (lost_history hn hg hb (string_prod
      (string_prod hU (string_prod a b)) hV) h g) (lost_history hn hg hb (string_prod
      (string_prod hU (string_prod b a)) hV) h g)

-- REPORTS
end SK
end
end
#check SK.assignment_nn
#print axioms SK.assignment_nn
#check SK.history_bound
#print axioms SK.history_bound
#check SK.lost_history
#print axioms SK.lost_history
#check SK.history_swap
#print axioms SK.history_swap
