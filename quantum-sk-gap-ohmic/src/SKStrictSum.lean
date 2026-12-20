module
public import SKOriginalLag

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

def equalityLeaf (S : Finset (Fin n)) (ps : List (Pair n)) (f : List (Pair n) → ℂ)
    (ss : List (Pair n)) :=
  if ps.length+ss.length = 2*freshSites S ps then f ss else 0

def principal (Γ β : ℝ) (S : Finset (Fin n)) (t : HistoryTerm n) :=
  multiplier Γ t * pairingSum t.edges (equalityLeaf S t.edges (fun ss =>
    ∫ J, mixed ss (skTrace Γ β t.op) J ∂bondLaw n))

theorem retained_leaf {ps : List (Pair n)} (h : rooted S ps) (f : List (Pair n) → ℂ) :
    let z := pairingSum ps (equalityLeaf S ps f)
    z = 0 ∨ (growing S ps ∧ ∃ ss r, MatchLeaf ps ss r ∧ freshSites S ps = ss.length + r ∧ z = f ss) := by
  have t (ss r) (a : MatchLeaf ps ss r) (b : ps.toFinset.card < ss.length+r) :
      equalityLeaf S ps f ss = 0 := by
    have q := (leaf_counts a).1
    have v := (forest_exponent h a).2
    exact if_neg (by omega)
  rcases one_survivor ps _ t with z|⟨ss,r,a,_,w⟩
  · exact Or.inl z
  have q := (leaf_counts a).1
  by_cases b : freshSites S ps = ss.length+r
  · exact Or.inr ⟨((forest_exponent h a).2 b).1,ss,r,a,b,w.trans (if_pos (by omega))⟩
  exact Or.inl (w.trans (if_neg (by omega)))

variable {Γ β : ℝ} (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β)
include hn hg hb
theorem strict_term {k : ℕ} {t : HistoryTerm n} (h : verifiedTerm S k t) :
    ‖termMean Γ β t - principal Γ β S t‖ ≤ lossK Γ β k / n * charge false S t.edges := by
  let f := fun ss => ∫ J, mixed ss (skTrace Γ β t.op) J ∂bondLaw n
  have p : assignmentScale n t.edges.length (freshSites S t.edges) *
      ‖pairingSum t.edges f - pairingSum t.edges (equalityLeaf S t.edges f)‖ ≤
      t.edges.length.factorial * (orderCost β t.edges.length / n) := by
    rw [← pairing_sub]
    apply scale_pairing _ _ (by unfold assignmentScale;positivity) (by unfold orderCost;positivity)
    intro ss r a
    have q := (leaf_counts a).1
    have v := (forest_exponent h.2.2.1 a).1
    unfold equalityLeaf
    split
    · simp only [sub_self,norm_zero,mul_zero];unfold orderCost;positivity
    · rw [sub_zero]
      have b := leaf_bound hn hg hb (support_string h.2.2.2) a (δ := 1)
        (v := freshSites S t.edges) (by omega)
      rw [pow_one] at b
      exact b.trans (div_le_div_of_nonneg_right (order_cost_mono hb (by omega)) (by positivity))
  change ‖multiplier Γ t * pairingSum t.edges f - multiplier Γ t * _‖ ≤ _
  rw [←mul_sub]
  have c := cost_le hg β h.1
  have d : Γ^t.transverse * orderCost β t.edges.length * t.edges.length.factorial ≤ lossK Γ β k :=
    mul_le_mul c (Nat.cast_le.mpr (Nat.factorial_le (by have := h.1;omega)))
      (Nat.cast_nonneg _) (cost_nn ..)
  simp only [charge,Bool.false_eq_true,false_implies,if_true]
  rw [multiplier,bare,norm_mul,norm_mul,norm_mul,h.2.1,one_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg hg,norm_pow,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),inv_pow (n:ℝ),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left p (pow_nonneg hg t.transverse)
  have h2 := div_le_div_of_nonneg_right d (Nat.cast_nonneg n)
  unfold assignmentScale at h1
  exact (le_of_eq (by ring)).trans (h1.trans ((le_of_eq (by ring)).trans h2))

theorem strict_total (w : Word S) :
    positions (historiesOf w) (fun t => ‖termMean Γ β t - principal Γ β S t‖) ≤
      errorK Γ β S.card w.order / n := by
  refine (pos_le (fun t m => strict_term hn hg hb (verify_history w t m))).trans ?_
  rw [pos_left]
  have u := (count_rate hn false (Finset.Subset.refl S) w).trans (rate_all ..)
  refine (mul_le_mul_of_nonneg_left u (div_nonneg (loss_nn ..) (Nat.cast_nonneg n))).trans_eq ?_
  unfold errorK allRate;ring

theorem strict_error (w : Word S) :
    ‖averaged Γ β (fun J => w.eval Γ J) - positions (historiesOf w) (principal Γ β S)‖ ≤
      errorK Γ β S.card w.order / n := by
  have u := (canonical_estimate hn hg hb w).2.2.1
  rw [u]
  exact (pos_diff (fun _ _ => le_rfl)).trans (strict_total hn hg hb w)

-- REPORTS
end SK
end
end
#check SK.retained_leaf
#print axioms SK.retained_leaf
#check SK.strict_term
#print axioms SK.strict_term
#check SK.strict_total
#print axioms SK.strict_total
#check SK.strict_error
#print axioms SK.strict_error
