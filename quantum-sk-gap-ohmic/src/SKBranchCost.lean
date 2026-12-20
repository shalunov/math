module
public import SKCharges

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}
variable {ps : List (Pair n)} {j : ℕ}

theorem charge_step (hn : 0 < n) (b : Bool) (S : Finset (Fin n))
    (ps : List (Pair n)) (e : Pair n) :
    charge b S (e::ps) ≤ ((if eligible b S ps e then 1 else 0) + (n:ℝ)⁻¹) * charge b S ps := by
  have nn := charge_nn b S ps
  have v : (0:ℝ) ≤ if eligible b S ps e then 1 else 0 := by split <;> simp
  by_cases a : b = true → growing S (e::ps)
  · have d : b = true → growing S ps := fun m => (a m).1
    rw [charge,charge,if_pos a,if_pos d]
    by_cases m : e.val.1 ∈ reached S ps ∧ e.val.2 ∈ reached S ps
    · have q : eligible b S ps e := by
        cases b with
        | false => exact m
        | true => exact (a rfl).2.resolve_right (by simp [m.1,m.2])
      have t : freshSites S (e::ps) = freshSites S ps := by
        rw [freshSites,reached,insert_eq_of_mem m.2,insert_eq_of_mem m.1];rfl
      rw [t,if_pos q,add_mul,one_mul]
      exact le_add_of_nonneg_right (by positivity)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left v) (by positivity))
      rw [← pow_succ']
      have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hi) (fresh_step _ _ _ m)
  · rw [charge,if_neg a]
    exact mul_nonneg (add_nonneg v (by positivity)) nn

def branchRate (b : Bool) (q j : ℕ) := 2 * (oldCount b q j + (q+j) + (q+j))

theorem incident_budget (hn : 0 < n) (b : Bool) (h : rooted S ps) (hj : ps.length ≤ j)
    (u : T ⊆ reached S ps) :
    (∑ e ∈ incident T, charge b S (e::ps)) ≤
      ((oldCount b S.card j : ℝ) + (↑(S.card+j) : ℝ)) * charge b S ps := by
  have nn := charge_nn b S ps
  refine (sum_le_sum (s := incident T) (fun e _ => charge_step hn b S ps e)).trans ?_
  rw [← sum_mul,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  apply mul_le_mul_of_nonneg_right _ nn
  apply add_le_add (Nat.cast_le.mpr (old_count b _ h hj))
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  exact_mod_cast (incident_count T).trans
    (Nat.mul_le_mul_right n ((card_le_card u).trans (support_size h hj)))

theorem children_budget (hn : 0 < n) (b : Bool) (t : HistoryTerm n) (qs : List (Pair n))
    (h : rooted S (t.edges++qs)) (hj : (t.edges++qs).length ≤ j) (ht : T ⊆ S) :
    positions (children T t) (fun v => charge b S (v.edges++qs)) ≤
      branchRate b S.card j * charge b S (t.edges++qs) := by
  have u := in_old ht t.edges qs
  have p := incident_budget hn b h hj u
  have q := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr ((card_le_card u).trans (support_size h hj)))
    (charge_nn b S (t.edges++qs))
  rw [pos_children]
  simp only [positions,edgeKids,siteKids,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,List.cons_append,sum_add_distrib,sum_const,nsmul_eq_mul]
  unfold branchRate
  push_cast at p q ⊢
  linarith

-- REPORTS
end SK
end
end
#check SK.charge_step
#print axioms SK.charge_step
#check SK.incident_budget
#print axioms SK.incident_budget
#check SK.children_budget
#print axioms SK.children_budget
