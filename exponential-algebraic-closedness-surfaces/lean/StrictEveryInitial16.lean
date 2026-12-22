module
public import StrictFrozenFan16
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 StrictCone.Freeze15
variable {n m q k d:ℕ} {B:Set (Vec k)}
/-- Finite signed orders are retained, including negative orders. The native
coefficient limit is taken against the actual (possibly transcendental) arc. -/
theorem FrozenBank.all_initials {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {L:ℝ→Vec (n+1)} {p x}
    (C:FrozenBank B n τ x p L) (inj:Function.Injective C.data.w) (Y:Set (Vec (k+n)))
    (valid:∀ω:CoordRing B→ₐ[ℂ]ℂ,ω C.h≠0→C.data.valid Y ω) (lim:Tendsto p atTop (𝓝 x))
    (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹) (w:Space n):
    let s:=inCoeff C.residue (fun i=>(C.order i:ℝ)+costDir C.data.w w i)
    s≠0 ∧incidenceComplete C.data.w s:=by
  classical
  let b (i:Fin C.data.m):ℝ:=(C.order i:ℝ)+costDir C.data.w w i
  let s:=inCoeff C.residue b
  let S:Finset (Fin C.data.m):=Finset.univ.filter fun i=>C.data.A i≠0
  have sj:C.pivot∈S:=by simp [S,C.live]
  obtain ⟨j,jm,le⟩:=S.exists_min_image b ⟨_,sj⟩
  have rn (i):C.residue i≠0 ↔C.data.A i≠0:=C.residue_ne i
  have jn:low C.residue b j:=⟨(rn j).mpr (Finset.mem_filter.mp jm).2,fun i hi=>le i (by simp [S,(rn i).mp hi])⟩
  have sn:s≠0:=fun z=>(inCoeff_ne.mpr jn) (congrFun z j)
  refine ⟨sn,?_⟩
  let G (t:ℝ):Space (n+1):=negHead (Real.log t • w)
  let D (t:ℝ):=expV (realShift G t)
  let U (t:ℝ):=scaledRecord C.data.w (C.data.coeffs (τ (p t))) (D t)
  let h (t:ℝ):ℂ:=(Real.exp (b j*Real.log t):ℂ)
  let A (t:ℝ):= h t • U t
  have sc (i t):score G C.data.w C.order i t= -(b i*Real.log t):=by
    rw [score];change scalarPhase _ (negHead _) -_=_
    rw [tail_eval,←qrow_apply,map_smul,smul_eq_mul,qrow_apply];unfold b costDir;ring
  have expan (i) (hi:C.data.A i≠0):∀ᶠ t in atTop,A t i=C.unit i (p t)*(Real.exp ((b j-b i)*Real.log t):ℂ):=by
    filter_upwards [lim.eventually (C.O1.2 i hi).2.2,time,eventually_gt_atTop (0:ℝ)] with R eq ts pos
    have nz:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr pos.ne'
    have one:U R i=C.unit i (p R)*(Real.exp (score G C.data.w C.order i R):ℂ):=by
      unfold U D;rw [exp_scaled,exp_score _ _ _ _ pos]
      change (τ (p R) (C.data.A i)/τ (p R) (C.data.Q i))*_ = _
      rw [show τ (p R) (C.data.A i)/τ (p R) (C.data.Q i)=(p R 0)^C.order i*C.unit i (p R) from eq (ts.trans_ne (inv_ne_zero nz)),ts];ring
    change h R*U R i=_
    rw [one,sc,sub_mul,sub_eq_add_neg,Real.exp_add,Complex.ofReal_mul];unfold h;ring
  have co:Tendsto A atTop (𝓝 s):=by
    refine tendsto_pi_nhds.mpr fun i=>?_
    by_cases dead:C.data.A i=0
    · have none:¬low C.residue b i:=fun h=>(rn i).mp h.1 dead
      simpa [A,U,s,inCoeff,none,scaledRecord,ChowData.coeffs,dead] using (tendsto_const_nhds (f:=atTop (α:=ℝ)) (x:=(0:ℂ)))
    have uc:=(C.O1.2 i dead).1.continuousAt.tendsto.comp lim
    by_cases eq:b j=b i
    · have lowi:low C.residue b i:=⟨(rn i).mpr dead,fun h hn=>eq ▸ jn.2 h hn⟩
      apply (show Tendsto (fun t=>C.unit i (p t)) atTop (𝓝 (s i)) by simpa [s,inCoeff,lowi,residue,dead,Function.comp_def] using uc).congr'
      filter_upwards [expan i dead] with t h;simpa [eq] using h.symm
    · have neg:b j-b i<0:=sub_neg.mpr (lt_of_le_of_ne (jn.2 i ((rn i).mpr dead)) eq)
      have none:¬low C.residue b i:=fun h=>neg.not_ge (sub_nonneg.mpr (h.2 j jn.1))
      have el:=Real.tendsto_exp_atBot.comp (Real.tendsto_log_atTop.const_mul_atTop_of_neg neg)
      have dl:=uc.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp el)
      apply (show Tendsto (fun t=>C.unit i (p t)*(Real.exp ((b j-b i)*Real.log t):ℂ)) atTop (𝓝 (s i)) by simpa [s,inCoeff,none,Function.comp_def] using dl).congr' ((expan i dead).mono fun t h=>h.symm)
  have good:∀ᶠ t in atTop,incidenceComplete C.data.w (A t):=by
    filter_upwards [lim.eventually C.O1.1,time,eventually_gt_atTop (0:ℝ)] with t eq ts pos
    have pn:p t 0≠0:=ts.trans_ne (inv_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne'))
    have hit:=(valid (τ (p t)) (eq pn).1).2.2.2.2.2
    exact heval_smul_complete _ (scaled_complete _ _ (complete_of_projective _ _ _ hit) _ (fun _=>Complex.exp_ne_zero _)) _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
  have nt:Tendsto (fun j:ℕ=>(j:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩:=eventually_atTop.mp (nt.eventually good)
  let T (j:ℕ):ℝ:=(j+N:ℕ)
  have ttop:Tendsto T atTop atTop:=nt.comp (tendsto_atTop_mono (fun j=>Nat.le_add_right j N) tendsto_id)
  exact limit_incidence C.data.w (fun j=>A (T j)) s (fun j=>HSupport C.data.w (A (T j))) (co.comp ttop) (fun _=>Subset.rfl)
    (fun j H=>(hN (j+N) (Nat.le_add_left N j) H).mp) (distinct_live inj sn)
end EAC.ResultI.Phase15
end
