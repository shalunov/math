module
public import ImplicitGate14
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.SurfaceSigns
open Polynomial
variable {I J : Type} {n : ℕ}

private theorem coord_analytic (i : Fin n) (z : Space n) :
    AnalyticAt ℝ (fun v : Space n => v i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).analyticAt z

private theorem mv_analytic (p : MvPolynomial J ℝ) {a : Space n} {v : Space n → J → ℝ}
    (hv : ∀ i, AnalyticAt ℝ (fun t => v t i) a) :
    AnalyticAt ℝ (fun t => MvPolynomial.eval (v t) p) a := by
  induction p using MvPolynomial.induction_on with
  | C d => simpa using (analyticAt_const (v := d) (x := a) (𝕜 := ℝ))
  | add p q hp hq => simpa only [map_add,Pi.add_def] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,MvPolynomial.eval_X,Pi.mul_def] using hp.mul (hv i)

theorem val_analytic (q : Equation I n) (x : I → ℝ) (z : Space (n+1)) :
    AnalyticAt ℝ (fun w => val q (x,w)) z := by
  let v := fun w : Space (n+1) => Sum.elim x (Fin.tail w)
  have hv (j) : AnalyticAt ℝ (fun w => v w j) z := by
    rcases j with i|j
    · exact analyticAt_const
    exact coord_analytic j.succ z
  induction q using Polynomial.induction_on with
  | C p => simpa [val,sp,v] using mv_analytic p hv
  | add p q hp hq => simpa [val,sp,Pi.add_def] using hp.add hq
  | monomial m d ih => simpa [val,sp,pow_succ,mul_assoc,Pi.mul_def] using ih.mul (coord_analytic 0 z)

def axis (i : Fin n) : Space n := Pi.single i 1
def part (F : Space n → ℝ) (z : Space n) (i : Fin n) := fderiv ℝ F z (axis i)

def putL (e : Equiv.Perm (Fin (n+1))) : Space n × ℝ →L[ℝ] Space (n+1) :=
  ContinuousLinearMap.pi fun i => Fin.cases (ContinuousLinearMap.snd ℝ (Space n) ℝ)
    (fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (Space n) ℝ)) (e.symm i)

theorem putL_coord (e : Equiv.Perm (Fin (n+1))) (w : Space n × ℝ) (i : Fin (n+1)) :
    putL e w (e i) = Local.put w.2 w.1 i := by
  simp only [putL,ContinuousLinearMap.pi_apply,e.symm_apply_apply]
  cases i using Fin.cases <;> rfl

def baseAt (e : Equiv.Perm (Fin (n+1))) (z : Space (n+1)) : Space n := fun i => z (e i.succ)

theorem rebuilt (e : Equiv.Perm (Fin (n+1))) (z : Space (n+1)) :
    putL e (baseAt e z,z (e 0)) = z := by
  funext k
  obtain ⟨k,rfl⟩ := e.surjective k
  rw [putL_coord]
  cases k using Fin.cases <;> rfl

theorem vertical_axis (e : Equiv.Perm (Fin (n+1))) :
    putL e (0,1) = axis (e 0) := by
  funext k
  obtain ⟨k,rfl⟩ := e.surjective k
  rw [putL_coord]
  cases k using Fin.cases with
  | zero => simp [Local.put,axis]
  | succ k => simp [Local.put,axis]

theorem cross_axis (e : Equiv.Perm (Fin (n+1))) (i : Fin n) :
    putL e (axis i,0) = axis (e i.succ) := by
  funext k
  obtain ⟨k,rfl⟩ := e.surjective k
  rw [putL_coord]
  cases k using Fin.cases with
  | zero => simp [Local.put,axis]
  | succ k => simp [Local.put,axis,Pi.single_apply]

theorem first_part (q : Equation I n) (x : I → ℝ) (z : Space (n+1)) :
    part (fun w => val q (x,w)) z 0 = val q.derivative (x,z) := by
  let f := fun t => Local.put t (Fin.tail z)
  have hf : HasDerivAt f (axis 0) (z 0) := by
    apply hasDerivAt_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => simpa [axis,f,Local.put] using hasDerivAt_id' (z 0)
    | succ i => simpa [axis,f,Local.put,Pi.single_apply] using hasDerivAt_const (z 0) ((Fin.tail z) i)
  have he : f (z 0) = z := Fin.cons_self_tail z
  have hv := (val_analytic q x (f (z 0))).differentiableAt.hasFDerivAt.comp_hasDerivAt (z 0) hf
  rw [he] at hv
  have hd := (sp q x (Fin.tail z)).hasDerivAt (z 0)
  have e : (fun w => val q (x,w)) ∘ f = fun t => (sp q x (Fin.tail z)).eval t := by
    funext t; rfl
  rw [e] at hv
  simpa [part,val,sp,derivative_map] using hv.unique hd

/-- At every pivot-dominant regular root there is a genuine analytic implicit branch
over the other coordinates. Its two first partials are normalized at the root, and both
are strictly less than two on a whole (point-dependent) open neighborhood. -/
theorem pivot_branch {F : Space (n+1) → ℝ} {z : Space (n+1)} (hF : AnalyticAt ℝ F z)
    (h0 : F z = 0) (e : Equiv.Perm (Fin (n+1))) (hne : part F z (e 0) ≠ 0)
    (hdom : ∀ i, |part F z i| ≤ |part F z (e 0)|) :
    ∃ g : Space n → ℝ, AnalyticAt ℝ g (baseAt e z) ∧ g (baseAt e z) = z (e 0) ∧
      (∀ᶠ v in 𝓝 (baseAt e z), F (putL e (v,g v)) = 0) ∧
      (∀ᶠ w in 𝓝 (baseAt e z,z (e 0)), F (putL e w) = 0 → g w.1 = w.2) ∧
      (∀ i, |part g (baseAt e z) i| ≤ 1) ∧
      ∀ᶠ v in 𝓝 (baseAt e z), ∀ i, |part g v i| < 2 := by
  let a := baseAt e z
  let t := z (e 0)
  let P := F ∘ putL e
  have ez : putL e (a,t) = z := rebuilt e z
  have ha : AnalyticAt ℝ P (a,t) := (ez.symm ▸ hF).comp (putL e |>.analyticAt _)
  have hdiff := (show DifferentiableAt ℝ F (putL e (a,t)) from ez.symm ▸ hF.differentiableAt).hasFDerivAt
  have hd : HasFDerivAt P ((fderiv ℝ F z).comp (putL e)) (a,t) := by
    have h := hdiff.comp (a,t) (putL e).hasFDerivAt
    rwa [ez] at h
  have h := hd.comp_hasDerivAt t (((hasDerivAt_const t a).prodMk (hasDerivAt_id' t)))
  have h' : HasDerivAt (fun y => P (a,y)) (part F z (e 0)) t := by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,vertical_axis,part] using h
  obtain ⟨g,hg,he,hsol,huniq⟩ := Geo.simple_branch ha (show P (a,t) = 0 by change F (putL e (a,t))=0; rwa [ez]) h' hne
  have hgD := hg.differentiableAt.hasFDerivAt
  have he' : (a,g a) = (a,t) := by rw [he]
  have hp : HasFDerivAt P ((fderiv ℝ F z).comp (putL e)) (a,g a) := he'.symm ▸ hd
  have hcomp := hp.comp a ((hasFDerivAt_id a).prodMk hgD)
  have hzero := hcomp.unique ((hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) a).congr_of_eventuallyEq hsol)
  have bounds (i : Fin n) : |part g a i| ≤ 1 := by
    have eq := congrArg (fun L : Space n →L[ℝ] ℝ => L (axis i)) hzero
    change fderiv ℝ F z (putL e (axis i,part g a i)) = 0 at eq
    have ee : (axis i,part g a i) = (axis i,0) + part g a i • ((0:Space n), (1:ℝ)) := by simp
    rw [ee,map_add,map_smul,cross_axis,vertical_axis,map_add,map_smul,smul_eq_mul] at eq
    have heq : part g a i * part F z (e 0) = -part F z (e i.succ) := by
      change fderiv ℝ F z (axis (e i.succ)) + part g a i * fderiv ℝ F z (axis (e 0)) = 0 at eq
      unfold part at *
      linarith
    have hab := congrArg abs heq
    rw [abs_mul,abs_neg] at hab
    apply (le_of_mul_le_mul_right (a := |part F z (e 0)|) _ (abs_pos.mpr hne))
    simpa [hab] using hdom (e i.succ)
  refine ⟨g,hg,he,hsol,huniq,bounds,?_⟩
  apply eventually_all.mpr
  intro i
  have hc : ContinuousAt (fun v => part g v i) a :=
    (ContinuousLinearMap.apply ℝ ℝ (axis i)).continuous.continuousAt.comp hg.fderiv.continuousAt
  exact hc.abs.eventually (gt_mem_nhds (lt_of_le_of_lt (bounds i) (by norm_num)))

end EAC.ResultI.Count.HP.Uniform.SurfaceSigns
end
