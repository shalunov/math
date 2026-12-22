module
public import WeightedRowEnergy15
public import WeightedLogSlope15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15
variable {n:ℕ}

theorem time_row_variation (μ:Measure (Vec (n+1))) (J:Fin (n+1)→Vec (n+1)→ℂ) (li:∀i,LocallyIntegrable (J i) μ) (cl:RowClosed μ J)
    (E:Vec (n+1)→ℝ) (ej:∀ᵐ x ∂μ,J 0 x=(E x:ℂ)) (ρ:Vec (n+1)→ℝ) (rs:Smooth (fun x=>(ρ x:ℂ))) (rc:HasCompactSupport ρ)
    (g:ℝ→ℝ) (gs:ContDiff ℝ ∞ g):
    |∫x,deriv g (timeIm x)*((ρ x)^2*E x) ∂μ|≤
      2*∑i,∫x,2*|g (timeIm x)*ρ x| *‖dz i (fun y=>(ρ y:ℂ)) x‖*‖J i x‖ ∂μ:=by
  let r:=fun x=>(ρ x:ℂ)
  let ψ:=fun x=>r x*r x
  have cc:HasCompactSupport r:=rc.comp_left Complex.ofReal_zero
  have z:=row_multiplier μ J li cl ψ (rs.mul rs) cc.mul_left g gs
  let v:=fun i x=>(g (timeIm x):ℂ)*(dz i ψ x*J i x)
  let I:=∫x,deriv g (timeIm x)*((ρ x)^2*E x) ∂μ
  have h:(∫x,((deriv g (timeIm x):ℝ):ℂ)*(ψ x*J 0 x) ∂μ)=(I:ℂ):=by
    dsimp only [I];rw [←integral_complex_ofReal];apply integral_congr_ae
    filter_upwards [ej] with x hx;dsimp [ψ,r];rw [hx];push_cast;ring
  rw [h] at z
  change (∑i,∫x,v i x ∂μ)+(-Complex.I/2)*(I:ℂ)=0 at z
  have eq:(-Complex.I/2)*(I:ℂ)= -(∑i,∫x,v i x ∂μ):=by linear_combination z
  have eqn:|I|=2*‖∑i,∫x,v i x ∂μ‖:=by
    have e:=congrArg norm eq
    simp [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs] at e
    linarith
  rw [show (∫x,deriv g (timeIm x)*((ρ x)^2*E x) ∂μ)=I from rfl,eqn]
  gcongr 1
  apply (norm_sum_le ..).trans;apply Finset.sum_le_sum;intro i _
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae;apply ae_of_all;intro x
  have d:dz i ψ=(fun x=>dz i r x*r x+r x*dz i r x):=derivSlot_mul false i rs rs
  have two:dz i ψ x=2*r x*dz i r x:=by rw [d];ring
  dsimp only [v];rw [two];simp only [norm_mul,Complex.norm_real,Complex.norm_ofNat,Real.norm_eq_abs,abs_mul,r];ring

end EAC.ResultI.Weighted15
end
