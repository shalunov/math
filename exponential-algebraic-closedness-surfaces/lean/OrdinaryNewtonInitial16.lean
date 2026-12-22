module
public import OrdinaryNewtonCounts16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
variable {d:ℕ} {I:Type*}
def rate (a:Fin d→₀ℕ) (w:WeightCone d):ℝ:=wt (fun i=>(a i:ℤ)) w
theorem rate_injective {w:WeightCone d} (gw:w∈genericRates d):Function.Injective (fun a=>rate a w):=by
  intro a c eq
  by_contra ne
  let r:Row d:=fun i=>(a i:ℤ)-(c i:ℤ)
  have rn:r≠0:=by
    intro z;apply ne;ext i
    exact_mod_cast sub_eq_zero.mp (congrFun z i)
  exact gw r rn (by change wt ((fun i=>(a i:ℤ))-(fun i=>(c i:ℤ))) w=0;rw [wt_sub];exact sub_eq_zero.mpr eq)

def maxRate (P:MvPolynomial (Fin d) ℂ) (w:WeightCone d) (ne:P≠0):ℝ:=
  P.support.sup' (support_nonempty.mpr ne) (fun a=>rate a w)
theorem normalized_sum {J:Type} [Fintype J] [DecidableEq J] {l:Filter I} (b:I→ℝ) (bp:∀k,0<b k)
    (small:Tendsto b l (𝓝 0)) (F:J→I→ℂ) (nz:∀j k,F j k≠0) (val:J→ℝ)
    (lim:∀j,Tendsto (fun k=>b k*Real.log ‖F j k‖) l (𝓝 (val j))) (j:J) (peak:∀i,i≠j→val i<val j):
    Tendsto (fun k=>b k*Real.log ‖∑i,F i k‖) l (𝓝 (val j)) ∧ ∀ᶠ k in l,∑i,F i k≠0:=by
  have crush (i:J)(ne:i≠j):Tendsto (fun k=>F i k/F j k) l (𝓝 0):=by
    apply Metric.tendsto_nhds.mpr;intro ε ep
    have h:=(lim i).sub (lim j)
    have q:=small.mul_const (Real.log ε);rw [zero_mul] at q
    filter_upwards [h.eventually_lt q (sub_neg.mpr (peak _ ne))] with k lt
    rw [dist_zero_right,norm_div]
    apply (Real.log_lt_log_iff (div_pos (norm_pos_iff.mpr (nz _ _)) (norm_pos_iff.mpr (nz _ _))) ep).mp
    rw [Real.log_div (norm_ne_zero_iff.mpr (nz _ _)) (norm_ne_zero_iff.mpr (nz _ _))]
    exact (mul_lt_mul_iff_right₀ (bp k)).mp (by rwa [mul_sub])
  let G:=fun k=>(∑i,F i k)/F j k
  have g:Tendsto G l (𝓝 1):=by
    have tot:=tendsto_finsetSum (f:=fun i k=>F i k/F j k) (a:=fun i=>if i=j then (1:ℂ) else 0) Finset.univ (x:=l) (by
      intro i _;split
      · subst i;simpa [nz] using (tendsto_const_nhds (x:=(1:ℂ)) (f:=l))
      exact crush _ (by assumption))
    simpa [G,Finset.sum_div] using tot
  have gn:∀ᶠk in l,G k≠0:=g.eventually_ne one_ne_zero
  have sg:∀ᶠk in l,(∑i,F i k)≠0:=gn.mono fun k h e=>h (by simp [G,e])
  refine ⟨?_,sg⟩
  have logg:Tendsto (fun k=>Real.log ‖G k‖) l (𝓝 (Real.log ‖(1:ℂ)‖)):= (Real.continuousAt_log (by simp)).tendsto.comp g.norm
  have both:=(small.mul logg).add (lim j)
  simp only [zero_mul,zero_add] at both
  apply both.congr' (sg.mono fun k ne=>?_ )
  change b k*Real.log ‖(∑i,F i k)/F j k‖+b k*Real.log ‖F j k‖=_
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr ne) (norm_ne_zero_iff.mpr (nz _ _))];ring

/-- Exact valuation along arbitrary moving complex torus phases, not just
on the positive exponential ray. Generic rates rule out leading ties. -/
theorem log_evaluation {l:Filter I} (x:I→Vec d) (tor:∀k,Torus (x k)) (b:I→ℝ) (bp:∀k,0<b k)
    (small:Tendsto b l (𝓝 0)) (w:WeightCone d) (gw:w∈genericRates d)
    (lim:Tendsto (fun k=>b k • logvec (x k)) l (𝓝 w)) (P:MvPolynomial (Fin d) ℂ) (ne:P≠0):
    Tendsto (fun k=>b k*Real.log ‖eval (x k) P‖) l (𝓝 (maxRate P w ne)) ∧ ∀ᶠk in l,eval (x k) P≠0:=by
  let J:=↥P.support
  let a:=fun j:J =>fun i=>(j.val i:ℤ)
  let F:=fun (j:J) k=>P.coeff j.val*chi (a j) (x k)
  have cf (j:J):P.coeff j.val≠0:=mem_support_iff.mp j.property
  have χ (j:J)(k):chi (a j) (x k)≠0:=mon_torus (fun _:Fin 1=>a j) (tor k) 0
  have term (j:J):Tendsto (fun k=>b k*Real.log ‖F j k‖) l (𝓝 (rate j.val w)):=by
    have ct:Continuous (wt (a j)):=by unfold wt;fun_prop
    have h:=(small.mul_const (Real.log ‖P.coeff j.val‖)).add (ct.continuousAt.tendsto.comp lim)
    rw [zero_mul,zero_add] at h
    apply h.congr;intro k
    simp only [F,Function.comp_apply,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (cf j)) (norm_ne_zero_iff.mpr (χ j k)),log_chi _ _ (tor k),wt_smul,mul_add]
  obtain ⟨m,hm,em⟩:=Finset.exists_mem_eq_sup' (support_nonempty.mpr ne) (fun m=>rate m w)
  let j:J:=⟨m,hm⟩
  have mx:maxRate P w ne=rate j.val w:=em
  have win (i:J)(neq:i≠j):rate i.val w<rate j.val w:=by
    refine lt_of_le_of_ne ?_ (fun h=>neq (Subtype.ext (rate_injective gw h)))
    rw [←mx];exact Finset.le_sup' (fun m=>rate m w) i.property
  have z:=normalized_sum b bp small F (fun i k=>mul_ne_zero (cf i) (χ i k)) _ term j win
  have e (k):eval (x k) P=∑i:J,F i k:=by
    rw [eval_eq',Finset.sum_coe_sort P.support (fun j=>P.coeff j*chi (fun i=>(j i:ℤ)) (x k))]
    simp [chi]
  simpa only [e,mx] using z
end EAC.ResultI.StrictCone.Newton16
end
