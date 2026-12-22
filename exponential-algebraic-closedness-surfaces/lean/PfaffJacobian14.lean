module
public import RolleLeaves14
public import MaximalMinor14
public import Mathlib.Algebra.MvPolynomial.PDeriv
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open MvPolynomial
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ
variable {n : ℕ}
def pairing (q : Fin n→Poly n) (z v : Space n) := ∑j, eval z (q j)*v j

theorem poly_deriv (q : Poly n) {c : ℝ→Space n} {v : Space n} {t : ℝ} (h : HasDerivAt c v t) :
    HasDerivAt (fun s => eval (c s) q) (pairing (fun i => pderiv i q) (c t) v) t := by
  have h' := hasDerivAt_pi.mp h
  induction q using MvPolynomial.induction_on with
  | C a => simpa [pairing] using hasDerivAt_const t a
  | add q s hq hs =>
    simpa only [map_add,pairing,add_mul,Finset.sum_add_distrib,Pi.add_apply] using hq.fun_add hs
  | mul_X q i hq =>
    have H := hq.mul (h' i)
    simp only [map_mul,eval_X]
    convert! H using 1
    unfold pairing
    simp only [pderiv_mul,map_add,map_mul,eval_X,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _;ring
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      simp [pderiv_X_of_ne ne.symm]
    · simp

theorem eval_cont (p : Poly n) : Continuous (fun z : Space n => eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (show Continuous (fun _ : Space n => a) from continuous_const)
  | add p q hp hq => simpa only [map_add,Pi.add_def] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,eval_X,Pi.mul_def] using hp.mul (continuous_apply i)

/-- Symmetric presentation of the primitive graphs and ordinary polynomial equations.
Rows of the contact matrix are polynomials even for exp and arctan. -/
inductive Constraint (n : ℕ)
  | polynomial : Poly n → Constraint n
  | leaf : Bool → Poly n → Poly n → Constraint n
namespace Constraint
def holds : Constraint n → Space n→Prop
  | .polynomial q,z => eval z q=0
  | .leaf e u v,z => eval z v=value e (eval z u)
def row : Constraint n→ Fin n→Poly n
  | .polynomial q,j => pderiv j q
  | .leaf e u v,j => if e then pderiv j v - v * pderiv j u
                      else (1+u^2)*pderiv j v - pderiv j u
def integral : Constraint n→Space n→ℝ
  | .polynomial q,z => eval z q
  | .leaf e u v,z => level e (eval z u) (eval z v)
def factor : Constraint n→Space n→ℝ
  | .polynomial _,_ => 1
  | .leaf e u _,z => scale e (eval z u)

theorem holds_iff (q : Constraint n) (z : Space n) : q.holds z ↔ q.integral z=0 := by
  cases q with
  | polynomial _ => rfl
  | leaf e u v => exact (level_zero e _ _).symm

theorem factor_ne (q : Constraint n) (z : Space n) : q.factor z ≠ 0 := by
  cases q with
  | polynomial _ => exact one_ne_zero
  | leaf e _ _ => exact scale_ne e _

theorem primitive (q : Constraint n) {c : ℝ→Space n} {v : Space n} {t} (h : HasDerivAt c v t) :
    HasDerivAt (fun s => q.integral (c s)) (q.factor (c t)*pairing q.row (c t) v) t := by
  cases q with
  | polynomial q =>
    change HasDerivAt (fun s => eval (c s) q) (1 * pairing (fun i => pderiv i q) _ _) t
    rw [one_mul];exact poly_deriv q h
  | leaf e u y =>
    have H := level_deriv e (poly_deriv u h) (poly_deriv y h)
    convert! H using 1
    congr 1
    cases e <;> simp [pairing,row,form,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]

theorem row_annihilates (q : Constraint n) {c : ℝ→Space n} {v : Space n} {t}
    (h : HasDerivAt c v t) (H : ∀ᶠ s in 𝓝 t,q.holds (c s)) : pairing q.row (c t) v=0 := by
  have eq : (fun s => q.integral (c s)) =ᶠ[𝓝 t] fun _=>0 :=
    H.mono (fun s hs => (q.holds_iff _).1 hs)
  have hz := ((q.primitive h).congr_of_eventuallyEq eq.symm).unique (hasDerivAt_const t 0)
  exact (mul_eq_zero.mp hz).resolve_left (q.factor_ne _)

end Constraint
def jacobian (q : Fin n→Constraint n) : Poly n := (Matrix.of fun i j => (q i).row j).det

theorem jac_zero {q : Fin n→Constraint n} {z v : Space n} (hv : v≠0)
    (h : ∀i,pairing (q i).row z v=0) : eval z (jacobian q)=0 := by
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => eval z ((q i).row j)
  have eq : eval z (jacobian q) = A.det := (eval z).map_det _
  rw [eq]
  by_contra ne
  apply hv
  apply Matrix.mulVec_injective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ne))
  simpa using (show A.mulVec v=0 from funext h)

/-- A regular arc of n polynomial/primitive equations in ℝ^(n+1) between two
hits of a further equation passes through the zero of ONE ordinary multivariate
polynomial, while the previous n equations remain satisfied. Only the
parameter interval between the hits needs to be regular. -/
theorem jac_rolle (q : Fin n→Constraint (n+1)) (last : Constraint (n+1))
    {c d : ℝ→Space (n+1)} {a b : ℝ} (hab : a<b) (hc : ContinuousOn c (Icc a b))
    (hd : ∀t∈Ioo a b,HasDerivAt c (d t) t) (reg : ∀t∈Ioo a b,d t≠0)
    (locus : ∀t∈Ioo a b,∀i,(q i).holds (c t))
    (ha : last.holds (c a)) (hb : last.holds (c b)) :
    ∃t∈Ioo a b, (∀i,(q i).holds (c t)) ∧ eval (c t) (jacobian (Fin.cons last q))=0 := by
  have cont : Continuous last.integral := by
    cases last with
    | polynomial p => exact eval_cont p
    | leaf e u y =>
      cases e
      · exact (eval_cont y).sub (Real.continuous_arctan.comp (eval_cont u))
      exact ((eval_cont y).mul (Real.continuous_exp.comp (eval_cont u).neg)).sub continuous_const
  have hd' t (ht : t∈Ioo a b) := last.primitive (hd t ht)
  have eq := ((last.holds_iff _).1 ha).trans ((last.holds_iff _).1 hb).symm
  obtain ⟨t,ht,zero⟩ := exists_hasDerivAt_eq_zero hab (cont.continuousOn.comp hc (mapsTo_univ _ _)) eq hd'
  refine ⟨t,ht,locus t ht,jac_zero (reg t ht) ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact (mul_eq_zero.mp zero).resolve_left (last.factor_ne _)
  | succ i =>
    apply (q i).row_annihilates (hd t ht)
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact locus s hs i

end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
