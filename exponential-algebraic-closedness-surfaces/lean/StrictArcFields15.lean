module
public import StrictMeromorphicAx15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone.Mero
variable {n k : ℕ}

/-- Evaluate a polynomial on a family of honest meromorphic representatives.
The result is its usual pointwise evaluation in the punctured germ ring. -/
theorem eval_rep (f : Fin n → ℂ → ℂ) (hf : ∀ j, MeromorphicAt (f j) 0)
    (P : MvPolynomial (Fin n) ℂ) :
    (aeval (fun j => germ (f j) (hf j)) P).val = raw (fun t => eval (fun j => f j t) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [aeval_C,eval_C]; rfl
  | add p q hp hq =>
    rw [map_add]
    change (aeval (fun j => germ (f j) (hf j)) p).val + (aeval (fun j => germ (f j) (hf j)) q).val = _
    rw [hp,hq]
    apply eq_germ.mpr
    exact .of_forall fun t => (map_add _ _ _).symm
  | mul_X p i hp =>
    rw [map_mul,aeval_X]
    change (aeval (fun j => germ (f j) (hf j)) p).val * raw (f i) = _
    rw [hp]
    apply eq_germ.mpr
    exact .of_forall fun t => (by simp)

theorem constant_of_deriv_germ {f : ℂ → ℂ} (an : AnalyticAt ℂ f 0)
    (h : D (germ f an.meromorphicAt) = 0) : f =ᶠ[𝓝 (0:ℂ)] (fun _ => f 0) := by
  obtain ⟨c,hc⟩ := constants_exact _ |>.mp h
  have punct : f =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => c) := eq_germ.mp (congrArg Subtype.val hc)
  have whole := (an.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp punct
  exact whole.trans (.of_forall (fun _ => whole.self_of_nhds.symm))

theorem germ_linear (x : ℂ → Vec n) (an : ∀ j, AnalyticAt ℂ (fun t => x t j) 0)
    (a : Row n) :
    (∑ j, (a j : M) * germ (fun t => x t j) (an j).meromorphicAt).val = raw (fun t => lin a (x t)) := by
  let P : MvPolynomial (Fin n) ℂ := ∑ j, C (a j : ℂ) * X j
  have e := eval_rep (fun j t => x t j) (fun j => (an j).meromorphicAt) P
  simpa only [P,map_sum,map_mul,aeval_C,map_intCast,aeval_X,eval_C,eval_X,lin] using e

theorem constant_row (x : ℂ → Vec n) (an : ∀ j, AnalyticAt ℂ (fun t => x t j) 0) (a : Row n)
    (h : ∑ j, (a j : M) * D (germ (fun t => x t j) (an j).meromorphicAt) = 0) :
    (fun t => lin a (x t)) =ᶠ[𝓝 (0:ℂ)] (fun _ => lin a (x 0)) := by
  have af : AnalyticAt ℂ (fun t => lin a (x t)) 0 := by
    apply Finset.analyticAt_fun_sum
    exact fun j _ => analyticAt_const.mul (an j)
  apply constant_of_deriv_germ af
  have e : (∑ j, (a j : M) * germ (fun t => x t j) (an j).meromorphicAt) =
      germ (fun t => lin a (x t)) af.meromorphicAt := Subtype.ext (germ_linear x an a)
  rw [← e]
  simpa only [← zsmul_eq_mul,map_sum,map_zsmul] using h

def moved (w : Point n) (b z : Vec n) : Point n := (w.1,w.2 * expo (z-b))

theorem moved_character (w : Point n) (b z : Vec n) (A : Rows k n)
    (level : addMap A z = addMap A b) : monMap A (moved w b z).2 = monMap A w.2 := by
  have eq : addMap A (z-b) = 0 := by
    rw [← integralRows_apply,map_sub,integralRows_apply,integralRows_apply,level,sub_self]
  funext i
  have hh : chi (A i) (w.2 * expo (z-b)) = chi (A i) w.2 * Complex.exp (lin (A i) (z-b)) := by
    rw [← chi_expo]
    simp [chi,mul_zpow,Finset.prod_mul_distrib]
  exact hh.trans (by rw [show lin (A i) (z-b) = 0 from congrFun eq i,Complex.exp_zero,mul_one]; rfl)

theorem moved_analytic (w : Point n) (b : Vec n) (x : ℂ → Vec n)
    (a : ∀ j, AnalyticAt ℂ (fun t => x t j) 0) (i : Fin n) :
    AnalyticAt ℂ (fun t => (moved w b (x t)).2 i) 0 :=
  analyticAt_const.mul ((a i).sub analyticAt_const).cexp

theorem moved_log (w : Point n) (b : Vec n) (x : ℂ → Vec n)
    (a : ∀ j, AnalyticAt ℂ (fun t => x t j) 0) (i : Fin n) :
    let g := germ (fun t => (moved w b (x t)).2 i) (moved_analytic w b x a i).meromorphicAt
    D g = g * D (germ (fun t => x t i) (a i).meromorphicAt) := by
  apply Subtype.ext
  apply (eq_germ (f := deriv (fun t => (moved w b (x t)).2 i))
    (g := fun t => (moved w b (x t)).2 i * deriv (fun s => x s i) t)).mpr
  filter_upwards [nhdsWithin_le_nhds (a i).eventually_analyticAt] with t ht
  have h := ((ht.differentiableAt.hasDerivAt.sub_const (b i)).cexp.const_mul (w.2 i)).deriv
  simpa only [moved,expo,Pi.mul_apply,Pi.sub_apply,mul_assoc] using h

end EAC.ResultI.StrictCone.Mero
end
