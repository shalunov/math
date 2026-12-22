module
public import OrdinaryNewtonInitial16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14
variable {d n:ℕ} {I:Type*}
def newtonHeight (P:Polynomial (BP d)) (pn:P≠0) (w:WeightCone d) (s:ℝ):ℝ:=
  P.support.sup' (Polynomial.support_nonempty.mpr pn) (fun i=>
    (if h:P.coeff i≠0 then maxRate (P.coeff i) w h else 0)+(i:ℝ)*s)

theorem coefficient_transform {l:Filter I} (x:I→Vec d) (tor:∀k,Torus (x k)) (b:I→ℝ) (bp:∀k,0<b k)
    (small:Tendsto b l (𝓝 0)) (w:WeightCone d) (gw:w∈genericRates d)
    (lim:Tendsto (fun k=>b k • logvec (x k)) l (𝓝 w)) (P:Polynomial (BP d)) (pn:P≠0) (s:ℝ):
    Tendsto (fun k=>b k*Real.log (height (spec P (x k)) (Real.exp (s/b k)))) l (𝓝 (newtonHeight P pn w s)):=by
  let R:=fun k=>Real.exp (s/b k)
  let H:=fun k=>height (spec P (x k)) (R k)
  let J:=↥P.support
  let E:=fun i:ℕ=> (if h:P.coeff i≠0 then maxRate (P.coeff i) w h else 0)+(i:ℝ)*s
  have un (j:J):P.coeff j.val≠0:=Polynomial.mem_support_iff.mp j.property
  let V:=fun (k:I)(j:J)=>‖MvPolynomial.eval (x k) (P.coeff j.val)‖*(R k)^j.val
  have ratej (j:J):Tendsto (fun k=>b k*Real.log (V k j)) l (𝓝 (E j.val)):=by
    obtain ⟨m,live⟩:=log_evaluation x tor b bp small w gw lim (P.coeff j.val) (un j)
    have h:=m.add_const ((j.val:ℝ)*s)
    simpa only [E,dif_pos (un j)] using h.congr' (live.mono fun k nk=>by
      change _=b k * Real.log (‖_‖*(Real.exp (s/b k))^_)
      rw [Real.log_mul (norm_ne_zero_iff.mpr nk) (pow_ne_zero _ (Real.exp_pos _).ne'),Real.log_pow,Real.log_exp]
      field_simp [ne_of_gt (bp k)])
  have act (j:J):∀ᶠk in l,0<V k j:=(log_evaluation x tor b bp small w gw lim _ (un j)).2.mono fun k ne=>mul_pos (norm_pos_iff.mpr ne) (pow_pos (Real.exp_pos _) _)
  have lower (k)(j:J):V k j≤H k:=by
    simpa only [H,V,spec,Polynomial.coeff_map] using height_coeff (spec P (x k)) (R k) (Real.exp_pos _) j.val
  let N:=newtonHeight P pn w s
  obtain ⟨i,im,maxi⟩:=Finset.exists_mem_eq_sup' (Polynomial.support_nonempty.mpr pn) E
  let q:J:=⟨i,im⟩
  have em:N=E q.val:=maxi
  have all (j:J):E j.val≤N:=Finset.le_sup' E j.property
  have hit:∀ᶠk in l,∃j:J,H k=V k j:=by
    filter_upwards [act q] with k qp
    obtain ⟨m,mh⟩:=height_attained (spec P (x k)) (R k) (Real.exp_pos _)
    have mp:m∈P.support:=by
      by_contra no
      have z:P.coeff m=0:=not_ne_iff.mp (fun ne=>no (Polynomial.mem_support_iff.mpr ne))
      have d:H k=0:=by simpa [spec,z,H] using mh
      exact qp.not_ge ((lower k q).trans_eq d)
    exact ⟨⟨m,mp⟩,by simpa only [H,V,spec,Polynomial.coeff_map] using mh⟩
  apply tendsto_order.mpr
  constructor
  · intro a aN
    have below:∀ᶠk in l,a<b k*Real.log (V k q):=(ratej q).eventually_const_lt (em ▸ aN)
    filter_upwards [below,act q] with k lt pos
    exact lt.trans_le (mul_le_mul_of_nonneg_left (Real.log_le_log pos (lower k q)) (bp k).le)
  intro c cN
  have above (j:J):∀ᶠk in l,b k*Real.log (V k j)<c:=(ratej j).eventually_lt_const ((all j).trans_lt cN)
  filter_upwards [hit,eventually_all.mpr above] with k ⟨j,e⟩ h
  change b k*Real.log (H k)<c;rw [e];exact h j

/-- Exact Newton polygon with indexed multiplicity for a monic algebraic
fiber over a generic logarithmic base rate, valid for arbitrary complex
phases and even repeated roots. -/
theorem actual_hinge {l:Filter I} [l.NeBot] (x:I→Vec d) (tor:∀k,Torus (x k)) (b:I→ℝ) (bp:∀k,0<b k)
    (small:Tendsto b l (𝓝 0)) (w:WeightCone d) (gw:w∈genericRates d)
    (lim:Tendsto (fun k=>b k • logvec (x k)) l (𝓝 w)) (P:Polynomial (BP d)) (pn:P≠0) (y:I→Fin n→ℂ)
    (nz:∀k i,y k i≠0) (factor:∀ᶠk in l,spec P (x k)=bankPoly (y k)) (u:Fin n→ℝ)
    (rates:∀i,Tendsto (fun k=>b k*Real.log ‖y k i‖) l (𝓝 (u i))):
    hinge u=newtonHeight P pn w:=by
  funext s
  apply tendsto_nhds_unique (slope_transform y nz b bp small u rates s)
  exact (coefficient_transform x tor b bp small w gw lim P pn s).congr' (factor.mono fun k h=>by rw [h])
end EAC.ResultI.StrictCone.Newton16
end
