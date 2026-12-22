module
public import OrdinaryAnnularRatio16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
theorem reduce_pair (P Q:ℂ[X]) (pn:P≠0) (qn:Q≠0):
    ∃R p q:ℂ[X],R≠0 ∧ p≠0 ∧ q≠0 ∧ P=R*p ∧ Q=R*q ∧ ∀z,p.eval z=0→q.eval z≠0:=by
  by_cases clean:∀z,P.eval z=0→Q.eval z≠0
  · exact ⟨1,P,Q,one_ne_zero,pn,qn,(one_mul _).symm,(one_mul _).symm,clean⟩
  push Not at clean
  obtain ⟨a,az,bz⟩:=clean
  obtain ⟨p,e⟩:=dvd_iff_isRoot.mpr (show P.IsRoot a from az)
  obtain ⟨q,f⟩:=dvd_iff_isRoot.mpr (show Q.IsRoot a from bz)
  have pp:p≠0:=fun zero=>pn (by rw [e,zero,mul_zero])
  have qq:q≠0:=fun zero=>qn (by rw [f,zero,mul_zero])
  have lt:p.natDegree<P.natDegree:=by rw [e,natDegree_mul (X_sub_C_ne_zero _) pp,natDegree_X_sub_C];omega
  obtain ⟨R,p',q',rn,pn',qn',ep,eq,h⟩:=reduce_pair p q pp qq
  exact ⟨(X-C a)*R,p',q',mul_ne_zero (X_sub_C_ne_zero _) rn,pn',qn',by rw [e,ep,mul_assoc],by rw [f,eq,mul_assoc],h⟩
termination_by P.natDegree

theorem punctured_finite {E:Set ℂ} (ef:E.Finite) (z:ℂ):∀ᶠ w in 𝓝[≠] z,w∉E:=by
  induction E,ef using Set.Finite.induction_on with
  | empty=>simp
  | @insert a S na fs ih=>
    by_cases eq:a=z
    · subst a
      filter_upwards [self_mem_nhdsWithin,ih] with x (hx:x≠z) hs
      simpa using And.intro hx hs
    have ne:∀ᶠ w in 𝓝[≠] z,w≠a:=mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (Ne.symm eq))
    filter_upwards [ne,ih] with x hx hs
    simpa using And.intro hx hs

/-- On any open annulus where the actual ratio stays between two positive
finite bounds outside a finite exceptional set, all apparent poles/zeros
are removable after cancelling common factors. The degrees cannot grow. -/
theorem reduced_live (P Q:ℂ[X]) (pn:P≠0)(qn:Q≠0) (A E:Set ℂ) (ao:IsOpen A)(ef:E.Finite)
    (L H:ℝ)(lp:0<L)
    (band:∀z∈A,z∉E→L*‖Q.eval z‖≤‖P.eval z‖ ∧ ‖P.eval z‖≤H*‖Q.eval z‖):
    ∃R p q:ℂ[X], R≠0 ∧ p≠0 ∧ q≠0 ∧ P=R*p ∧ Q=R*q ∧ p.natDegree≤P.natDegree ∧ q.natDegree≤Q.natDegree ∧
      ∀z∈A,p.eval z≠0 ∧ q.eval z≠0:=by
  obtain ⟨R,p,q,rn,pa,qa,e,f,dis⟩:=reduce_pair P Q pn qn
  refine ⟨R,p,q,rn,pa,qa,e,f,by rw [e,natDegree_mul rn pa];omega,by rw [f,natDegree_mul rn qa];omega,?_⟩
  intro z za
  have bounds:∀ᶠu in 𝓝[≠] z,L*‖q.eval u‖≤‖p.eval u‖ ∧ ‖p.eval u‖≤H*‖q.eval u‖:=by
    filter_upwards [punctured_finite ef z,punctured_finite (R.finite_setOfPred_isRoot rn) z,mem_nhdsWithin_of_mem_nhds (ao.mem_nhds za)] with u ue (ur:R.eval u≠0) ua
    obtain ⟨b,c⟩:=band u ua ue
    rw [e,f,eval_mul,eval_mul,norm_mul,norm_mul] at b c
    have r:=norm_pos_iff.mpr ur
    constructor
    · apply le_of_mul_le_mul_right (a:=‖R.eval u‖) _ r
      linarith only [show L*‖q.eval u‖*‖R.eval u‖=L*(‖R.eval u‖*‖q.eval u‖) by ring, mul_comm ‖p.eval u‖ ‖R.eval u‖,b]
    apply le_of_mul_le_mul_right (a:=‖R.eval u‖) _ r
    linarith only [show H*‖q.eval u‖*‖R.eval u‖=H*(‖R.eval u‖*‖q.eval u‖) by ring, mul_comm ‖p.eval u‖ ‖R.eval u‖,c]
  have pc:Tendsto (fun u=>‖p.eval u‖) (𝓝[≠] z) (𝓝 ‖p.eval z‖):=p.continuous.continuousWithinAt.tendsto.norm
  have qc:Tendsto (fun u=>‖q.eval u‖) (𝓝[≠] z) (𝓝 ‖q.eval z‖):=q.continuous.continuousWithinAt.tendsto.norm
  have lo:=le_of_tendsto_of_tendsto (qc.const_mul L) pc (bounds.mono fun _ h=>h.1)
  have up:=le_of_tendsto_of_tendsto pc (qc.const_mul H) (bounds.mono fun _ h=>h.2)
  have qa:q.eval z≠0:=by
    intro zero;rw [zero,norm_zero,mul_zero] at up;exact dis z (norm_le_zero_iff.mp up) zero
  exact ⟨norm_pos_iff.mp ((mul_pos lp (norm_pos_iff.mpr qa)).trans_le lo),qa⟩
end EAC.ResultI.StrictCone.Newton16
end
