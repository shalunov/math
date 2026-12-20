module
public import SKSurvivor

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
theorem pairing_sub (ps : List (Pair n)) (f g : List (Pair n) → ℂ) :
    pairingSum ps (fun ss => f ss - g ss) = pairingSum ps f - pairingSum ps g := by
  match ps with
  | [] => simp only [pairingSum]
  | e::qs =>
    rw [pairingSum,pairingSum,pairingSum,
      pairing_sub qs (fun ss => f (e::ss)) (fun ss => g (e::ss)),add_sub_add_comm]
    congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split
    · exact pairing_sub (qs.eraseIdx i) f g
    · simp
termination_by ps.length
decreasing_by
  all_goals simp only [List.length_cons];try omega
  all_goals exact Nat.lt_succ_of_le (List.length_eraseIdx_le ..)

def orderCost (β : ℝ) (p : ℕ) : ℝ := (max 1 (2*β))^p * p.factorial

theorem order_cost_mono {β : ℝ} (hb : 0 ≤ β) {p s : ℕ} (h : s ≤ p) :
    (2*β)^s * s.factorial ≤ orderCost β p := by
  have t : 1 ≤ max 1 (2*β) := le_max_left _ _
  have q := (pow_le_pow_left₀ (by positivity) (le_max_right (1:ℝ) (2*β)) s).trans
    (pow_le_pow_right₀ t h)
  exact mul_le_mul q (Nat.cast_le.mpr (Nat.factorial_le h)) (by positivity) (by positivity)

theorem forest_leading {S : Finset (Fin n)} {ps : List (Pair n)}
    (h : rooted S ps) (f : List (Pair n) → ℂ) (L C : ℝ) (hl : 0 ≤ L) (hc : 0 ≤ C)
    (hd : ∀ ss r, MatchLeaf ps ss r → freshSites S ps < ss.length+r → L * ‖f ss‖ ≤ C) :
    ∃ z : ℂ, (z = 0 ∨ (growing S ps ∧ ∃ ss r, MatchLeaf ps ss r ∧
      freshSites S ps = ss.length + r ∧ z = f ss)) ∧
      L * ‖pairingSum ps f - z‖ ≤ ps.length.factorial * C := by
  let g := fun ss : List (Pair n) =>
    if ps.length + ss.length = 2*freshSites S ps then f ss else 0
  have top (ss r) (a : MatchLeaf ps ss r) (b : ps.toFinset.card < ss.length+r) :
      g ss = 0 := by
    have q := (leaf_counts a).1
    have v := (forest_exponent h a).2
    exact if_neg (by omega)
  refine ⟨pairingSum ps g,?_,?_⟩
  · rcases one_survivor ps g top with z|⟨ss,r,a,_,w⟩
    · exact Or.inl z
    have q := (leaf_counts a).1
    by_cases b : freshSites S ps = ss.length+r
    · exact Or.inr ⟨((forest_exponent h a).2 b).1,ss,r,a,b,w.trans (if_pos (by omega))⟩
    · exact Or.inl (w.trans (if_neg (by omega)))
  · rw [← pairing_sub]
    apply scale_pairing _ _ hl hc
    intro ss r a
    have q := (leaf_counts a).1
    have v := (forest_exponent h a).1
    unfold g
    split
    · simpa
    · rw [sub_zero]
      exact hd ss r a (by omega)

def gaussianWord (Γ β : ℝ) (A : Mat (Cube n)) (ps : List (Pair n)) :=
  ∫ J, monom J ps * skTrace Γ β A J ∂bondLaw n

theorem sk_forest {Γ β : ℝ} (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β)
    {A : Mat (Cube n)} (ha : stringUnit A) {S : Finset (Fin n)} {ps : List (Pair n)}
    (h : rooted S ps) :
    ∃ z : ℂ, (z = 0 ∨ (growing S ps ∧ ∃ ss r, MatchLeaf ps ss r ∧
      freshSites S ps = ss.length + r ∧ z = ∫ J, mixed ss (skTrace Γ β A) J ∂bondLaw n)) ∧
      assignmentScale n ps.length (freshSites S ps) * ‖gaussianWord Γ β A ps - z‖ ≤
        ps.length.factorial * (orderCost β ps.length / n) := by
  rw [gaussianWord,gaussian_pairings hg hb ha]
  apply forest_leading h _ _ _ (by unfold assignmentScale;positivity)
    (by unfold orderCost;positivity)
  intro ss r a v
  have q := leaf_bound hn hg hb ha a (δ := 1) (v := freshSites S ps) v
  rw [pow_one] at q
  exact q.trans (div_le_div_of_nonneg_right
    (order_cost_mono hb (by have := (leaf_counts a).1;omega)) (by positivity))

-- REPORTS
end SK
end
end
#check SK.pairing_sub
#print axioms SK.pairing_sub
#check SK.order_cost_mono
#print axioms SK.order_cost_mono
#check SK.forest_leading
#print axioms SK.forest_leading
#check SK.sk_forest
#print axioms SK.sk_forest
