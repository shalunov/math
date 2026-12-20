module
public import SKReach

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
theorem scale_pairing (ps : List (Pair n)) (f : List (Pair n) → ℂ) {L C : ℝ}
    (hl : 0 ≤ L) (hc : 0 ≤ C)
    (h : ∀ ss r, MatchLeaf ps ss r → L * ‖f ss‖ ≤ C) :
    L * ‖pairingSum ps f‖ ≤ ps.length.factorial * C := by
  match ps with
  | [] =>
    rw [pairingSum]
    simpa using h _ _ MatchLeaf.nil
  | e::qs =>
    have s := scale_pairing qs (fun ss => f (e::ss)) hl hc
      (fun ss r a => h _ _ (.single e a))
    have p (i : Fin qs.length) : L * ‖if qs[i] = e then pairingSum (qs.eraseIdx i) f else 0‖ ≤
        qs.length.factorial * C := by
      split
      next he =>
        have t := scale_pairing (qs.eraseIdx i) f hl hc (fun ss r a =>
          h ss (r+1) (by rw [← he];exact .join i a))
        exact t.trans (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.factorial_le (List.length_eraseIdx_le ..))) hc)
      next => simp only [norm_zero,mul_zero];positivity
    rw [pairingSum]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hl).trans ?_
    rw [mul_add]
    have v := Finset.sum_le_sum (s := Finset.univ) (fun i _ => p i)
    rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at v
    refine (add_le_add ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) hl).trans v) s).trans_eq ?_
    rw [List.length_cons,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
termination_by ps.length
decreasing_by
  all_goals simp only [List.length_cons];try omega
  all_goals exact Nat.lt_succ_of_le (List.length_eraseIdx_le ..)

def assignmentScale (n p v : ℕ) : ℝ := (n:ℝ)^v * (Real.sqrt n)⁻¹ ^ p

theorem pay_slots (hn : 0 < n) {p v s r δ : ℕ} (he : p = s + 2*r)
    (hv : v + δ ≤ s+r) (C : ℝ) (hc : 0 ≤ C) :
    assignmentScale n p v * (C * (Real.sqrt n)⁻¹ ^ s) ≤ C / (n:ℝ)^δ := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [assignmentScale,show (n:ℝ)^v * (Real.sqrt n)⁻¹ ^ p * (C * (Real.sqrt n)⁻¹ ^ s) =
    C * ((n:ℝ)^v * ((Real.sqrt n)⁻¹ ^ p * (Real.sqrt n)⁻¹ ^ s)) by ring,
    ← pow_add,show p+s=2*(s+r) by omega,pow_mul,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    inv_pow,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ← pow_add]
  exact pow_le_pow_right₀ hn' hv

theorem leaf_bound {Γ β : ℝ} (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β) {A : Mat (Cube n)}
    (ha : stringUnit A) {ps ss : List (Pair n)} {r v δ : ℕ}
    (q : MatchLeaf ps ss r) (hv : v + δ ≤ ss.length + r) :
    assignmentScale n ps.length v *
      ‖∫ J, mixed ss (skTrace Γ β A) J ∂bondLaw n‖ ≤
      (2 * β)^ss.length * ss.length.factorial / (n:ℝ)^δ := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by unfold assignmentScale;positivity))
    (pay_slots hn (leaf_counts q).1 hv ((2 * β)^ss.length * ss.length.factorial) (by positivity))
  have h := norm_integral_le_of_norm_le (μ := bondLaw n)
    (integrable_const ((2*β)^ss.length * ss.length.factorial * (Real.sqrt n)⁻¹ ^ ss.length))
    (Eventually.of_forall fun J => (microscopic_slots hg hb ha ss J).1)
  simpa using h

-- REPORTS
end SK
end
end
#check SK.scale_pairing
#print axioms SK.scale_pairing
#check SK.pay_slots
#print axioms SK.pay_slots
#check SK.leaf_bound
#print axioms SK.leaf_bound
