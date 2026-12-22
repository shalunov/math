module
public import OrdinaryMarkedNorm16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14
variable {d n:ℕ} {I:Type*}
theorem height_scale (p:ℂ[X]) (c:ℂ) (R:ℝ) (rp:0<R):
    height (C c*p) R=‖c‖*height p R:=by
  apply le_antisymm
  · obtain ⟨i,hi⟩:=height_attained (C c*p) R rp
    rw [hi,coeff_C_mul,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (height_coeff p R rp i) (norm_nonneg _)
  obtain ⟨i,hi⟩:=height_attained p R rp
  rw [hi,←mul_assoc,←norm_mul,←coeff_C_mul]
  exact height_coeff (C c*p) R rp i

theorem bank_full (y:Fin n→ℂ):(bankPoly y).coeff n=1:=by
  have mon:(bankPoly y).Monic:=monic_prod_of_monic _ _ (fun i _=>monic_X_sub_C _)
  have deg:(bankPoly y).natDegree=n:=by simp [bankPoly,natDegree_prod_of_monic _ _ (fun i _=>monic_X_sub_C (y i))]
  simpa only [deg] using mon.coeff_natDegree

theorem bank_height_pos (y:Fin n→ℂ) (R:ℝ)(rp:0<R):0<height (bankPoly y) R:=by
  have q:=height_coeff (bankPoly y) R rp n
  rw [bank_full,norm_one,one_mul] at q;exact (pow_pos rp n).trans_le q

/-- Normalized Newton envelope for a full nonmonic family, such as the
resultant of any rational character readout. No squarefreeness, phase
restriction, or monic specialization needed. -/
theorem normalized_hinge {l:Filter I} [l.NeBot] (x:I→Vec d) (tor:∀k,Torus (x k)) (b:I→ℝ) (bp:∀k,0<b k)
    (small:Tendsto b l (𝓝 0)) (w:WeightCone d) (gw:w∈genericRates d)
    (lim:Tendsto (fun k=>b k • logvec (x k)) l (𝓝 w)) (P:Polynomial (BP d)) (pn:P≠0) (ln:P.coeff n≠0)
    (y:I→Fin n→ℂ) (nz:∀k i,y k i≠0) (a:I→ℂ) (factor:∀ᶠk in l,spec P (x k)=C (a k)*bankPoly (y k)) (u:Fin n→ℝ)
    (rates:∀i,Tendsto (fun k=>b k*Real.log ‖y k i‖) l (𝓝 (u i))):
    hinge u=fun s=>newtonHeight P pn w s-maxRate (P.coeff n) w ln:=by
  funext s
  obtain ⟨lr,good⟩:=log_evaluation x tor b bp small w gw lim (P.coeff n) ln
  apply tendsto_nhds_unique (slope_transform y nz b bp small u rates s)
  apply ((coefficient_transform x tor b bp small w gw lim P pn s).sub lr).congr'
  filter_upwards [factor,good] with k eq nonzero
  have ea:MvPolynomial.eval (x k) (P.coeff n)=a k:=by
    have h:=congrArg (fun f:ℂ[X]=>f.coeff n) eq
    simpa only [spec,coeff_map,coeff_C_mul,bank_full,mul_one] using h
  rw [eq,ea,height_scale _ _ _ (Real.exp_pos _),Real.log_mul (norm_ne_zero_iff.mpr (ea ▸ nonzero))
      (bank_height_pos _ _ (Real.exp_pos _)).ne']
  ring
end EAC.ResultI.StrictCone.Newton16
end
