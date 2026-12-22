module
public import PfaffLineRegular14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open MvPolynomial
variable {n : ℕ}
theorem eval_smooth (p : Poly n) : ContDiff ℝ 1 (fun z : Space n=>eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (show ContDiff ℝ 1 (fun _ : Space n=>c) from contDiff_const)
  | add p q hp hq => simpa only [map_add,Pi.add_def] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,eval_X,Pi.mul_def] using hp.mul (contDiff_apply ℝ (fun _ : Fin n=>ℝ) i)
theorem Constraint.smooth (q : Constraint n) : ContDiff ℝ 1 q.integral := by
  cases q with
  | polynomial p => exact eval_smooth p
  | leaf e u y =>
    cases e
    · exact (eval_smooth y).sub (Real.contDiff_arctan.comp (eval_smooth u))
    exact ((eval_smooth y).mul (Real.contDiff_exp.comp (eval_smooth u).neg)).sub contDiff_const

def total (q : Fin n→Constraint n) (z : Space n) : Space n := fun i=>(q i).integral z
theorem total_smooth (q : Fin n→Constraint n) : ContDiff ℝ 1 (total q) := contDiff_pi.mpr (fun i=>(q i).smooth)
theorem total_apply (q : Fin n→Constraint n) (z v : Space n) (i : Fin n) :
    fderiv ℝ (total q) z v i = (q i).factor z*pairing (q i).row z v := by
  let c := fun t : ℝ=>z+t • v
  have at0 : c 0=z := by simp [c]
  have hd : HasDerivAt c v 0 := by
    apply hasDerivAt_pi.mpr;intro i
    simpa [c] using ((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (z i)
  have h := ((total_smooth q).differentiable (by simp) (c 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  have e := (hasDerivAt_pi.mp h i).unique ((q i).primitive hd)
  simpa only [at0] using e
theorem total_inj (q : Fin n→Constraint n) {z : Space n} (nz : eval z (jacobian q)≠0) :
    Function.Injective (fderiv ℝ (total q) z) := by
  intro v w hw;apply sub_eq_zero.mp;by_contra ne;apply nz
  apply jac_zero ne
  intro i
  have e : fderiv ℝ (total q) z (v-w)=0 := by rw [map_sub,hw,sub_self]
  have e' := congrFun e i
  rw [total_apply] at e'
  exact (mul_eq_zero.mp e').resolve_left ((q i).factor_ne z)

def regularCurve (q:Fin n→Constraint (n+1)) (top : Constraint (n+1)) :=
  {z | (∀i,(q i).holds z) ∧ eval z (jacobian (Fin.cons top q))≠0}
theorem curve_inj (q:Fin n→Constraint (n+1)) (top : Constraint (n+1)) {D:Set (Space (n+1))}
    (hd : IsPreconnected D) (sub : D⊆regularCurve q top) : D.InjOn top.integral := by
  let W : Fin (n+1)→Constraint (n+1) := Fin.cons top q
  let V := {z|eval z (jacobian W)≠0}
  have op : IsOpen V := isOpen_ne_fun (eval_cont _) continuous_const
  have inc : D⊆Line14.axisSet (total W) V := fun z hz =>
    ⟨(sub hz).2,fun i=>((q i).holds_iff z).mp ((sub hz).1 i)⟩
  exact Line14.level_inj op (fun _ _=>(total_smooth W).contDiffAt) (fun _ H=>total_inj W H) hd inc

/-- After removing the nontransverse locus, a scalar primitive equation
contributes at most one solution per connected component left by the
previous equations and the nonzero *polynomial* determinant cut. -/
theorem transverse_count (q:Fin n→Constraint (n+1)) (top : Constraint (n+1)) {K}
    (h : PieceCover K (regularCurve q top)) :
    Size (fun z=>z∈regularCurve q top ∧ top.holds z) K := by
  obtain ⟨f,cf,cov⟩ := h
  have out : Size (fun z=>z∈regularCurve q top ∧ top.holds z) (Fintype.card (Fin K)*1) := by
    apply Size.cover (fun i z=>z∈f i ∧ top.holds z)
    · rintro z ⟨mem,hit⟩;obtain ⟨i,hi⟩ := mem_iUnion.mp (cov ▸ mem);exact ⟨i,hi,hit⟩
    intro i;apply Size.singleton
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    apply curve_inj q top (cf i) (cov ▸ subset_iUnion f i) hx hy
    exact ((top.holds_iff _).mp ex).trans ((top.holds_iff _).mp ey).symm
  simpa only [Fintype.card_fin,mul_one] using out
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
