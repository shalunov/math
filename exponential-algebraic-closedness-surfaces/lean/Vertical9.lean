module
public import Implicit9
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Geo
open Local
variable {n p b : ℕ}

/-- Vertical derivatives of the equation on the ordered row (j,s). -/
def fall (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | r+1 => fall d r * ((d-r : ℕ) : ℝ)

def jet (c : Box p b → ℝ) (r : ℕ) (v : Space p × ℝ) :=
  ∑ a, c a * (∏ i, v.1 i ^ (a i.succ).val) * fall (a 0).val r * v.2 ^ ((a 0).val-r)

theorem jet_base (c : Box p b → ℝ) (s : Fin p → Fin n) (x : Space n) (j : Fin n) :
    jet c 0 (x ∘ s,x j) = ∑ a, c a * monomial (Fin.cons j s) x a := by
  apply Finset.sum_congr rfl
  intro a _
  unfold monomial
  rw [Fin.prod_univ_succ]
  simp only [fall,Function.comp_apply,Fin.cons_zero,Fin.cons_succ,Nat.sub_zero]
  ring

theorem jet_analytic (c : Box p b → ℝ) (r : ℕ) (v : Space p × ℝ) :
    AnalyticAt ℝ (jet c r) v := by
  unfold jet
  apply Finset.analyticAt_fun_sum
  intro a _
  have h (i : Fin p) : AnalyticAt ℝ (fun u : Space p × ℝ => u.1 i) v :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i).analyticAt v.1).comp
      (f := Prod.fst) analyticAt_fst
  have hp : AnalyticAt ℝ (fun u : Space p × ℝ => ∏ i, u.1 i ^ (a i.succ).val) v :=
    Finset.analyticAt_fun_prod _ fun i _ => (h i).pow _
  exact ((analyticAt_const.mul hp).mul analyticAt_const).mul (analyticAt_snd.pow _)

theorem jet_deriv (c : Box p b → ℝ) (r : ℕ) (z : Space p) (t : ℝ) :
    HasDerivAt (fun y => jet c r (z,y)) (jet c (r+1) (z,t)) t := by
  unfold jet
  apply HasDerivAt.fun_sum
  intro a _
  simp only [fall,mul_assoc]
  exact ((hasDerivAt_pow _ t).const_mul _).const_mul _ |>.const_mul _

/-- A multiple root is simple for a suitable earlier derivative. The case
where all coefficients specialize to zero is explicitly excluded. -/
theorem simple_order {c : Box p b → ℝ} {z : Space p} {t : ℝ}
    (h0 : jet c 0 (z,t) = 0) (hne : ∃ y, jet c 0 (z,y) ≠ 0) :
    ∃ r : Fin b, jet c r.val (z,t) = 0 ∧ jet c (r.val+1) (z,t) ≠ 0 := by
  by_contra hn
  have ht (r : ℕ) (hr : r ≤ b) : jet c r (z,t) = 0 := by
    induction r with
    | zero => exact h0
    | succ r ih =>
      exact by_contra fun he => hn ⟨⟨r,hr⟩,ih (by omega),he⟩
  have hz (l : ℕ) : ∀ r : ℕ, r + l = b → ∀ y, jet c r (z,y) = 0 := by
    induction l with
    | zero =>
      intro r hr y
      rw [← ht r (by omega)]
      unfold jet
      apply Finset.sum_congr rfl
      intro a _
      rw [Nat.sub_eq_zero_of_le (show (a 0).val ≤ r from by have := (a 0).isLt; omega)]
      simp
    | succ l ih =>
      intro r hr y
      have h := jet_deriv c r z
      exact (is_const_of_deriv_eq_zero (fun v => (h v).differentiableAt)
        (fun v => (h v).deriv.trans (ih (r+1) (by omega) v)) y t).trans (ht r (by omega))
  obtain ⟨y,hy⟩ := hne
  exact hy (hz b 0 (by omega) y)

def nullBase (c : Box p b → ℝ) := {z : Space p | ∀ y, jet c 0 (z,y) = 0}

theorem null_empty {c : Box p b → ℝ} (hc : c ≠ 0) : interior (nullBase c) = ∅ := by
  let T := zeroSet (id : RowsOf p (p+1)) c
  have h : interior T = ∅ := by
    simpa [Function.comp_def] using empty_projection (id : RowsOf p (p+1)) hc (Subset.refl T)
  let f := fun v : Space (p+1) => fun i : Fin p => v i.succ
  have hs : f ⁻¹' interior (nullBase c) ⊆ T := by
    intro v hv
    have eq : (id : RowsOf p (p+1)) = Fin.cons 0 (fun i : Fin p => i.succ) := by
      funext i
      cases i using Fin.cases <;> simp
    have hv' : f v ∈ nullBase c := interior_subset hv
    change (∑ a, c a * monomial id v a) = 0
    rw [eq,← jet_base]
    exact hv' _
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hh : put 0 z ∈ f ⁻¹' interior (nullBase c) := by simpa [f,put]
  have he := interior_maximal hs (isOpen_interior.preimage
    (continuous_pi fun i => continuous_apply i.succ)) hh
  rw [h] at he
  exact he
end EAC.ResultI.Count.HP.Geo
end
