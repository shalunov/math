module
public import SKEnumeration

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}
def baseCost (Γ β : ℝ) := max 1 Γ * max 1 (2*β)
def costK (Γ β : ℝ) (k : ℕ) := baseCost Γ β ^ k * k.factorial
def lossK (Γ β : ℝ) (k : ℕ) := costK Γ β k * k.factorial
def errorK (Γ β : ℝ) (q k : ℕ) := lossK Γ β k * allRate q k
def gevreyC (Γ β : ℝ) (q : ℕ) := baseCost Γ β * (4*(q:ℝ)+6)

variable {Γ β : ℝ} {k p u : ℕ}

theorem cost_nn (Γ β : ℝ) (k : ℕ) : 0 ≤ costK Γ β k := by
  unfold costK baseCost;positivity

theorem loss_nn (Γ β : ℝ) (k : ℕ) : 0 ≤ lossK Γ β k :=
  mul_nonneg (cost_nn ..) (Nat.cast_nonneg _)

theorem cost_le (hg : 0 ≤ Γ) (β : ℝ) (h : u+p=k) :
    Γ^u * orderCost β p ≤ costK Γ β k := by
  have a := (pow_le_pow_left₀ hg (le_max_right (1:ℝ) Γ) u).trans
    (pow_le_pow_right₀ (le_max_left _ _) (show u ≤ k by omega))
  have b := pow_le_pow_right₀ (le_max_left (1:ℝ) (2*β)) (show p ≤ k by omega)
  rw [costK,baseCost,mul_pow,orderCost,← mul_assoc]
  exact mul_le_mul (mul_le_mul a b (by positivity) (by positivity))
    (Nat.cast_le.mpr (Nat.factorial_le (by omega))) (by positivity) (by positivity)

theorem term_budget_le (hg : 0 ≤ Γ) (β : ℝ) {t : HistoryTerm n} (h : verifiedTerm S k t) :
    termBudget Γ β S t ≤
      lossK Γ β k / n * charge false S t.edges + costK Γ β k * charge true S t.edges := by
  have v := cost_le hg β h.1
  have u : Γ^t.transverse * orderCost β t.edges.length * t.edges.length.factorial ≤ lossK Γ β k :=
    mul_le_mul v (Nat.cast_le.mpr (Nat.factorial_le (by have := h.1;omega)))
      (Nat.cast_nonneg _) (cost_nn ..)
  rw [termBudget,mul_add,add_div]
  apply add_le_add
  · simp only [charge,Bool.false_eq_true,false_implies,if_true]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right u (Nat.cast_nonneg n)) (by positivity))
    rw [inv_pow];ring
  · by_cases a : growing S t.edges
    · simp only [a,charge,if_true,implies_true]
      rw [inv_pow,← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right v (by positivity)
    · simp [a,charge]

theorem finite_gevrey (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β) (w : Word S) :
    ‖averaged Γ β (fun J => w.eval Γ J)‖ ≤
      gevreyC Γ β S.card ^ w.order * (w.order.factorial : ℝ)^2 +
        errorK Γ β S.card w.order / n := by
  have t := canonical_estimate hn hg hb w
  refine t.2.2.2.1.trans ?_
  change positions (historiesOf w) (termBudget Γ β S) ≤ _
  refine (pos_le (fun a m => term_budget_le hg β (verify_history w a m))).trans ?_
  rw [pos_add,pos_left,pos_left]
  have u := (count_rate hn false (Finset.Subset.refl S) w).trans (rate_all ..)
  have v := (count_rate hn true (Finset.Subset.refl S) w).trans (rate_growing ..)
  refine (add_le_add (mul_le_mul_of_nonneg_left u
    (div_nonneg (loss_nn ..) (Nat.cast_nonneg n))) (mul_le_mul_of_nonneg_left v (cost_nn ..))).trans_eq ?_
  rw [gevreyC,mul_pow (baseCost Γ β),errorK,lossK,costK,allRate]
  ring


theorem error_nn (Γ β : ℝ) (q k : ℕ) : 0 ≤ errorK Γ β q k :=
  mul_nonneg (loss_nn ..) (by unfold allRate;positivity)

theorem error_mono (Γ β : ℝ) (k : ℕ) {p q : ℕ} (h : p ≤ q) :
    errorK Γ β p k ≤ errorK Γ β q k := by
  unfold errorK allRate
  have u : (p:ℝ) ≤ q := Nat.cast_le.mpr h
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) (loss_nn ..)
  nlinarith

theorem gevrey_nn (Γ β : ℝ) (q : ℕ) : 0 ≤ gevreyC Γ β q := by
  unfold gevreyC baseCost;positivity

theorem gevrey_at (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β) (w : Word S) {q : ℕ} (hq : S.card ≤ q) :
    ‖averaged Γ β (fun J => w.eval Γ J)‖ ≤
      gevreyC Γ β q ^ w.order * (w.order.factorial : ℝ)^2 + errorK Γ β q w.order / n := by
  apply (finite_gevrey hn hg hb w).trans
  apply add_le_add _ (div_le_div_of_nonneg_right (error_mono _ _ _ hq) (by positivity))
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (gevrey_nn ..) ?_ _) (by positivity)
  unfold gevreyC
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq) (by norm_num)) _) (by unfold baseCost;positivity)

theorem microscopic_gevrey (hg : 0 ≤ Γ) (hb : 0 ≤ β) (q k : ℕ)
    (sites : ∀ n, Finset (Fin n)) (w : ∀ n, Word (sites n))
    (hq : ∀ᶠ n in atTop, (sites n).card ≤ q) (hk : ∀ᶠ n in atTop, (w n).order = k) :
    limsup (fun n => ‖averaged Γ β (fun J => (w n).eval Γ J)‖) atTop ≤
      gevreyC Γ β q ^ k * (k.factorial : ℝ)^2 := by
  let L := gevreyC Γ β q ^ k * (k.factorial : ℝ)^2
  have t : Tendsto (fun n : ℕ => L + errorK Γ β q k / n) atTop (𝓝 L) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := L)).add
      ((tendsto_const_nhds (x := errorK Γ β q k)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine (limsup_le_limsup ?_ (isCoboundedUnder_le_of_le _ (fun _ => norm_nonneg _))
    t.isBoundedUnder_le).trans_eq t.limsup_eq
  filter_upwards [hq,hk,eventually_gt_atTop 0] with n h e hn
  simpa only [e] using gevrey_at hn hg hb (w n) h

-- REPORTS
end SK
end
end
#check SK.cost_nn
#print axioms SK.cost_nn
#check SK.loss_nn
#print axioms SK.loss_nn
#check SK.cost_le
#print axioms SK.cost_le
#check SK.term_budget_le
#print axioms SK.term_budget_le
#check SK.finite_gevrey
#print axioms SK.finite_gevrey
#check SK.error_nn
#print axioms SK.error_nn
#check SK.error_mono
#print axioms SK.error_mono
#check SK.gevrey_nn
#print axioms SK.gevrey_nn
#check SK.gevrey_at
#print axioms SK.gevrey_at
#check SK.microscopic_gevrey
#print axioms SK.microscopic_gevrey
