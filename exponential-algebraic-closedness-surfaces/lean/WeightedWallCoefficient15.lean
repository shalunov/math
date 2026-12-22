module
public import WeightedLeviParts15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped ContDiff Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
open StrictCone (axis)
variable {n:ℕ}
theorem dir_ofReal (f:Vec n→ℝ) (sm:ContDiff ℝ ∞ f) (v:Vec n):
    dir v (fun x=>(f x:ℂ))=fun x=>(fderiv ℝ f x v:ℂ):=by
  funext x;exact congrArg (fun L:Vec n→L[ℝ]ℂ=>L v) ((Complex.ofRealCLM.hasFDerivAt.comp x ((sm.differentiable (by simp)) x).hasFDerivAt).fderiv)
theorem dir2_ofReal (f:Vec n→ℝ) (sm:ContDiff ℝ ∞ f) (u v x:Vec n):
    dir u (dir v (fun y=>(f y:ℂ))) x=(Fan.second f x u v:ℂ):=by
  rw [dir_ofReal f sm]
  exact congrFun (dir_ofReal (fun y=>fderiv ℝ f y v) ((sm.fderiv_right (by simp)).clm_apply contDiff_const) u) x

theorem real_leviCoeff (i j:Fin n) (f:Vec n→ℝ) (sm:ContDiff ℝ ∞ f) (x:Vec n):
    4*leviCoeff i j (fun y=>(f y:ℂ)) x=Fan.levi4 f x (axis i) (axis j):=by
  let h:=fun y=>(f y:ℂ)
  have sf:Smooth h:=Complex.ofRealCLM.contDiff.comp sm
  rw [leviCoeff,dz_wop,db_wop _ sf]
  change 4*((dir (axis i) (wop Complex.I (axis j) h) x+ -Complex.I*dir (Complex.I • axis i) (wop Complex.I (axis j) h) x)/2)=_
  simp only [dir_wop _ _ _ sf,h,dir2_ofReal f sm,Fan.levi4,Complex.ofReal_add,Complex.ofReal_sub]
  linear_combination (norm:=ring_nf) -(↑(Fan.second f x (Complex.I • axis i) (Complex.I • axis j)):ℂ)*Complex.I_mul_I

namespace Fan
variable {I:Type*} [Fintype I] [Nonempty I]
def wall (A:I→Vec n→L[ℂ]ℂ) (ε:ℝ) (x:Vec n):ℂ:=(potential (imaginary A) ε x:ℂ)
theorem potential_smooth (A:I→Vec n→L[ℝ]ℝ) (ε:ℝ):ContDiff ℝ ∞ (potential A ε):=by
  have t (i:I):ContDiff ℝ ∞ (fun x=>terms A ε x i):=((A i).contDiff.div_const ε).exp
  have p:ContDiff ℝ ∞ (partition A ε):=ContDiff.sum (fun i _=>t i)
  exact contDiff_const.mul (p.log fun x=>(partition_pos A ε x).ne')
theorem wall_smooth (A:I→Vec n→L[ℂ]ℂ) (ε:ℝ):Smooth (wall A ε):=Complex.ofRealCLM.contDiff.comp (potential_smooth _ _)
theorem wall_coeff (A:I→Vec n→L[ℂ]ℂ) {ε:ℝ} (ep:0<ε) (x:Vec n) (i j:Fin n):
    4*leviCoeff i j (wall A ε) x=∑a,∑b,(pairWeight (imaginary A) ε x a b:ℂ)*edge A a b (axis i)*conj (edge A a b (axis j)):=
  (real_leviCoeff i j _ (potential_smooth _ _) x).trans (levi_pairs A ep ..)

theorem wall_gap (A:I→Vec n→L[ℂ]ℂ) {ε δ:ℝ} (ep:0<ε) (dp:0<δ) (x:Vec n):
    ‖wall A ε x-wall A δ x‖≤(ε+δ)*Real.log (Fintype.card I):=by
  obtain ⟨m,_,bm⟩:=Finset.exists_max_image (Finset.univ:Finset I) (fun i=>imaginary A i x) Finset.univ_nonempty
  have a:=potential_bounds (imaginary A) ep x m (fun j=>bm j (Finset.mem_univ _))
  have b:=potential_bounds (imaginary A) dp x m (fun j=>bm j (Finset.mem_univ _))
  have lp:0≤Real.log (Fintype.card I):=Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α:=I))
  rw [wall,wall,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [mul_nonneg ep.le lp,mul_nonneg dp.le lp]
end Fan
end EAC.ResultI.Weighted15
end
