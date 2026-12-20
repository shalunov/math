module
public import SKAssembly

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}
variable {Γ β : ℝ} {R : Finset (Fin n)}
def multiplier (Γ : ℝ) (t : HistoryTerm n) := bare n Γ t.transverse t.edges.length t.phase

theorem coeff_mean (hg : 0 ≤ Γ) (hb : 0 ≤ β) {t : HistoryTerm n} (h : stringUnit t.op) :
    termMean Γ β t = multiplier Γ t * gaussianWord Γ β t.op t.edges := by
  rw [termMean,← gaussian_pairings hg hb h];rfl

theorem join_swap_coeff (Γ : ℝ) (u a b v : HistoryTerm n) :
    multiplier Γ (join4 u b a v) = multiplier Γ (join4 u a b v) := by
  simp only [multiplier,bare,join4,mergeTerms,List.length_append,pow_add]
  ring

theorem join_swap_edges (Γ β : ℝ) (u a b v : HistoryTerm n) (M : Mat (Cube n)) :
    gaussianWord Γ β M (join4 u b a v).edges = gaussianWord Γ β M (join4 u a b v).edges := by
  unfold gaussianWord
  apply integral_congr_ae
  filter_upwards with J
  simp only [join4,mergeTerms,monom_append]
  ring

theorem transfer_loss (hn : 0 < n) (hg : 0 ≤ Γ) (β : ℝ) {t : HistoryTerm n} {k : ℕ}
    (h : verifiedTerm S k t) (x : ℂ)
    (e : assignmentScale n t.edges.length (freshSites S t.edges) * ‖x‖ ≤
      2 * (t.edges.length.factorial * (orderCost β t.edges.length / n))) :
    ‖multiplier Γ t * x‖ ≤ 2 * lossK Γ β k / n * charge false S t.edges := by
  have c := cost_le hg β h.1
  have d : Γ^t.transverse * orderCost β t.edges.length * t.edges.length.factorial ≤ lossK Γ β k :=
    mul_le_mul c (Nat.cast_le.mpr (Nat.factorial_le (by have := h.1;omega)))
      (Nat.cast_nonneg _) (cost_nn ..)
  simp only [charge,Bool.false_eq_true,false_implies,if_true]
  rw [multiplier,bare,norm_mul,norm_mul,norm_mul,h.2.1,one_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg hg,norm_pow,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),inv_pow (n:ℝ),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left e (pow_nonneg hg t.transverse)
  have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 2))
    (Nat.cast_nonneg n)
  unfold assignmentScale at h1
  exact (le_of_eq (by ring)).trans (h1.trans ((le_of_eq (by ring)).trans h2))

theorem matched_term (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β) (ht : T ⊆ S) (hr : R ⊆ S)
    (hd : Disjoint T R) {u a b v : HistoryTerm n} {i j k l : ℕ}
    (hu : verifiedTerm S i u) (ha : verifiedTerm T j a) (hc : verifiedTerm R k b)
    (hv : verifiedTerm S l v) :
    ‖termMean Γ β (join4 u a b v) - termMean Γ β (join4 u b a v)‖ ≤
      2 * lossK Γ β (i+(j+k)+l) / n * charge false S (join4 u a b v).edges := by
  have r : verifiedTerm S (i+(j+k)+l) (join4 u a b v) :=
    verify_merge (verify_merge hu (verify_merge (verify_enlarge ht ha) (verify_enlarge hr hc))) hv
  have s : verifiedTerm S (i+(k+j)+l) (join4 u b a v) :=
    verify_merge (verify_merge hu (verify_merge (verify_enlarge hr hc) (verify_enlarge ht ha))) hv
  rw [coeff_mean hg hb (support_string r.2.2.2),coeff_mean hg hb (support_string s.2.2.2),
    join_swap_coeff Γ u a b v,join_swap_edges Γ β u a b v,← mul_sub]
  apply transfer_loss hn hg β r
  have qa : a.edges ⊆ (join4 u a b v).edges := by
    intro x m;simp [join4,mergeTerms,m]
  have qb : b.edges ⊆ (join4 u a b v).edges := by
    intro x m;simp [join4,mergeTerms,m]
  exact history_swap hn hg hb r.2.2.1 ht hr hd qa qb ha.2.2.1 hc.2.2.1
    ha.2.2.2 hc.2.2.2 (support_string hu.2.2.2) (support_string hv.2.2.2)

-- REPORTS
end SK
end
end
#check SK.coeff_mean
#print axioms SK.coeff_mean
#check SK.join_swap_coeff
#print axioms SK.join_swap_coeff
#check SK.join_swap_edges
#print axioms SK.join_swap_edges
#check SK.transfer_loss
#print axioms SK.transfer_loss
#check SK.matched_term
#print axioms SK.matched_term
