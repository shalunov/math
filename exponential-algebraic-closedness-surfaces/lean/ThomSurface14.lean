module
public import JetMonotone14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.SurfaceSigns
open Polynomial
variable {I : Type} {n : ℕ}

/-- Reorder ambient coordinates *before* designating the vertical variable.
This is a polynomial in all the original unbounded parameters. -/
def coordQ (e : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) : Equation I n :=
  Fin.cases X (fun j => C (MvPolynomial.X (Sum.inr j))) (e.symm i)

def baseQ (e : Equiv.Perm (Fin (n+1))) : Coef I n →+* Equation I n :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    (Sum.elim (fun i => C (MvPolynomial.X (Sum.inl i))) (fun j => coordQ e j.succ))

def rotateQ (e : Equiv.Perm (Fin (n+1))) (q : Equation I n) : Equation I n :=
  eval₂ (baseQ e) (coordQ e 0) q

theorem coordQ_eval (e : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) (x : I → ℝ)
    (v : Space n) (t : ℝ) : (sp (coordQ e i) x v).eval t = putL e (v,t) i := by
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [putL_coord]
  cases i using Fin.cases <;> simp [coordQ,sp,Local.put]

theorem baseQ_eval (e : Equiv.Perm (Fin (n+1))) (p : Coef I n) (x : I → ℝ)
    (v : Space n) (t : ℝ) : (sp (baseQ e p) x v).eval t =
      MvPolynomial.eval (Sum.elim x (Fin.tail (putL e (v,t)))) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [baseQ,sp]
  | add f g hf hg => simpa only [map_add,sp,Polynomial.map_add,eval_add] using congrArg₂ (·+·) hf hg
  | mul_X p k hp =>
    rw [map_mul]
    simp only [sp,Polynomial.map_mul,eval_mul,map_mul,MvPolynomial.eval_X]
    rw [show (Polynomial.map (MvPolynomial.eval (Sum.elim x v)) ((baseQ e) p)).eval t = _ from hp]
    congr 1
    rcases k with i|j
    · simp [baseQ]
    simpa only [baseQ,MvPolynomial.eval₂Hom_X',Sum.elim_inr,sp,Fin.tail] using coordQ_eval e j.succ x v t

theorem rotate_eval (e : Equiv.Perm (Fin (n+1))) (q : Equation I n) (x : I → ℝ)
    (v : Space n) (t : ℝ) :
    (sp (rotateQ e q) x v).eval t = val q (x,putL e (v,t)) := by
  induction q using Polynomial.induction_on with
  | C p => simpa [rotateQ,val,sp] using baseQ_eval e p x v t
  | add f g hf hg => simpa [rotateQ,val,sp] using congrArg₂ (·+·) hf hg
  | monomial k c ih =>
    rw [pow_succ,← mul_assoc]
    simpa [rotateQ,val,sp] using congrArg₂ (·*·) ih (coordQ_eval e 0 x v t)

theorem sgn3_mono : Monotone sgn3 := by
  intro a b h
  unfold sgn3
  split_ifs
  all_goals first | decide | grind

/-- Real univariate Thom lemma. Matching signs at the two endpoints for every
derivative imply the same sign throughout the interval. -/
theorem thom_interval (d : ℕ) {p : ℝ[X]} (hd : p.natDegree ≤ d) {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ k ≤ d, sgn3 ((derivative^[k] p).eval a) = sgn3 ((derivative^[k] p).eval b)) :
    ∀ t ∈ Icc a b, sgn3 (p.eval t) = sgn3 (p.eval a) := by
  induction d generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hd)]
    simp
  | succ d ih =>
    have hdp : p.derivative.natDegree ≤ d :=
      (natDegree_derivative_le p).trans (by omega)
    have hds (k : ℕ) (hk : k ≤ d) : sgn3 ((derivative^[k] p.derivative).eval a) =
        sgn3 ((derivative^[k] p.derivative).eval b) := by
      simpa only [Function.iterate_succ_apply] using hs (k+1) (by omega)
    have H := ih hdp hds
    have hc := p.continuous.continuousOn (s := Icc a b)
    have hdiff : DifferentiableOn ℝ p.eval (interior (Icc a b)) :=
      fun t _ => (p.hasDerivAt t).differentiableAt.differentiableWithinAt
    have hab' : sgn3 (p.eval a) = sgn3 (p.eval b) := hs 0 (by omega)
    by_cases hneg : sgn3 (p.derivative.eval a) = 0
    · have hm : AntitoneOn p.eval (Icc a b) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hc hdiff
        intro t ht
        rw [(p.hasDerivAt t).deriv]
        by_contra! hn
        have he := (H t (interior_subset ht)).trans hneg
        simp [sgn3,not_lt_of_ge hn.le,hn.ne'] at he
      intro t ht
      exact le_antisymm (sgn3_mono (hm (left_mem_Icc.mpr hab) ht ht.1))
        (hab' ▸ sgn3_mono (hm ht (right_mem_Icc.mpr hab) ht.2))
    have hm : MonotoneOn p.eval (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hc hdiff
      intro t ht
      rw [(p.hasDerivAt t).deriv]
      by_contra! hn
      exact hneg (by simpa [sgn3,hn] using (H t (interior_subset ht)).symm)
    intro t ht
    exact le_antisymm (hab' ▸ sgn3_mono (hm ht (right_mem_Icc.mpr hab) ht.2))
      (sgn3_mono (hm (left_mem_Icc.mpr hab) ht ht.1))

theorem thom_unique {d : ℕ} {p : ℝ[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ d) {a b : ℝ}
    (ha : p.eval a = 0) (hb : p.eval b = 0)
    (hs : ∀ k ≤ d, sgn3 ((derivative^[k] p).eval a) = sgn3 ((derivative^[k] p).eval b)) : a = b := by
  have no {a b : ℝ} (h : a < b) (h₀ : p.eval a = 0)
      (H : ∀ k ≤ d, sgn3 ((derivative^[k] p).eval a) = sgn3 ((derivative^[k] p).eval b)) : False := by
    refine Ioo_infinite h ((finite_setOfPred_isRoot hp).subset (show Ioo a b ⊆ {t | p.IsRoot t} from ?_))
    intro t ht
    have eq := thom_interval d hd h.le H t (Ioo_subset_Icc_self ht)
    rw [h₀] at eq
    change p.eval t = 0
    by_contra h'
    by_cases h'' : p.eval t < 0 <;> simp [sgn3,h',h''] at eq
  rcases lt_trichotomy a b with h|h|h
  · exact (no h ha hs).elim
  · exact h
  exact (no h hb (fun k hk => (hs k hk).symm)).elim

end EAC.ResultI.Count.HP.Uniform.SurfaceSigns
end
