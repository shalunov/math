module
public import Ends12
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
namespace EAC.ResultI.Count.HP.Path.RealSigns

theorem lower_degree {p : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d+1)
    (h : p.coeff (d+1) = 0) : p.natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases he : i = d+1
  · rwa [he]
  exact natDegree_le_iff_coeff_eq_zero.mp hp i (by omega)

/-- Cancel a potential highest term only on the stratum where the chosen
    denominator coefficient is nonzero. The formula is total on all strata. -/
theorem cancel_degree {p q : ℝ[X]} {d j : ℕ} (hp : p.natDegree ≤ d + j + 1)
    (hq : q.natDegree ≤ d+1) (hn : q.coeff (d+1) ≠ 0) :
    (p - C (p.coeff (d+1+j) / q.coeff (d+1)) * q * X^j).natDegree ≤ d+j := by
  apply lower_degree
  · apply (natDegree_sub_le _ _).trans
    refine max_le hp (natDegree_mul_le.trans ?_)
    rw [natDegree_X_pow]
    exact (Nat.add_le_add_right ((natDegree_C_mul_le _ _).trans hq) j).trans (by omega)
  rw [show d+j+1 = d+1+j by omega,coeff_sub,coeff_mul_X_pow,coeff_C_mul,
    div_mul_cancel₀ _ hn,sub_self]

variable {α : Type} {A : Params α} {p q : α → ℝ[X]}

theorem remainder (hp : Coeffs A p) (hq : Coeffs A q) (d j : ℕ) :
    ∃ r : α → ℝ[X], Coeffs A r ∧
      ∀ x, (q x).natDegree ≤ d+1 → (q x).coeff (d+1) ≠ 0 →
        (p x).natDegree ≤ d+j →
        (r x).natDegree ≤ d ∧ ∃ v : ℝ[X], p x = r x + v*q x := by
  induction j generalizing p with
  | zero =>
    refine ⟨p,hp,fun x _ _ h => ⟨h,0,by simp⟩⟩
  | succ j ih =>
    let t := fun x => (p x).coeff (d+1+j) / (q x).coeff (d+1)
    have ht : Coeffs A (fun x => C (t x)) :=
      Coeffs.scalar (f := t) ((hp.coeff _).div (hq.coeff _))
    obtain ⟨r,hr,h⟩ := ih (hp.sub ((ht.mul hq).mul (.fixed A (X^j))))
    refine ⟨r,hr,?_⟩
    intro x hQ hn hP
    obtain ⟨le,v,e⟩ := h x hQ hn (cancel_degree hP hQ hn)
    refine ⟨le,v + C (t x) * X^j,?_⟩
    change p x - C (t x)*q x*X^j = r x + v*q x at e
    rw [add_mul,← add_assoc,← e]
    ring

theorem add_quotient {p q r v : ℝ[X]} {n : ℝ} (hq : q ≠ 0) (e : p = r + v*q)
    (h : Index (ratio r q) n) : Index (ratio p q) n := by
  apply h.shift v.continuous
  intro a
  filter_upwards [poly_near q hq a] with x hx
  rw [ratio,ratio,e,eval_add,eval_mul,add_div,mul_div_cancel_right₀ _ hx]

/-- Signed Euclidean recursion on a uniform upper bound. A branch with vanishing
    leading coefficient recurses on the same pair with a smaller bound. -/
theorem index_step (p q : α → ℝ[X]) (hp : Coeffs A p) (hq : Coeffs A q) (d : ℕ) :
    ∃ s : α → ℝ, Step A s ∧ ∀ x, (q x).natDegree ≤ d → Index (ratio (p x) (q x)) (s x) := by
  classical
  induction d generalizing p q with
  | zero =>
    refine ⟨_,Step.const A 0,?_⟩
    intro x hx
    obtain ⟨c,hc⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hx)
    rw [← hc]
    apply Index.regular
    change Continuous (fun t => (p x).eval t / (C c).eval t)
    simp only [eval_C,div_eq_mul_inv]
    exact (p x).continuous.mul continuous_const
  | succ d ih =>
    obtain ⟨s,hs,hs'⟩ := ih p q hp hq
    obtain ⟨j,hj⟩ := hp.bd
    obtain ⟨r,hr,hrem⟩ := remainder hp hq d j
    obtain ⟨u,hu,hu'⟩ := ih q r hq hr
    obtain ⟨l,b,hl,hb,lim⟩ := ends hq hr
    refine ⟨_,Step.branch (hq.drop (d+1)) hs (hb.flip hl hu),?_⟩
    intro x hx
    by_cases h : (q x).coeff (d+1) = 0
    · simpa only [h,ite_true] using hs' x (lower_degree hx h)
    obtain ⟨le,v,e⟩ := hrem x hx h ((hj x).trans (Nat.le_add_left _ _))
    have nz : q x ≠ 0 := fun e => h (by rw [e,coeff_zero])
    simp only [h,ite_false]
    exact add_quotient nz e ((hu' x le).swap (lim x).1 (lim x).2)
end EAC.ResultI.Count.HP.Path.RealSigns
end
