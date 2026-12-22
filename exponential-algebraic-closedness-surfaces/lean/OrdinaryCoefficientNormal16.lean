module
public import OrdinaryUniformMass16
public import StrictOrdinaryCovariance16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Ordinary16 Weighted15 Normal14 Density
variable {d n N:ℕ} {W:Set (Point n)} {L:Layout W d} {S:Set (Vec N)} {π:Vec N→Vec 3}
theorem Catalogue.coefficient_normal (C:Catalogue L)(i:Occupied C.occ)(Q:WeightCone n→L[ℝ]ℝ×ℝ)
    {ε:ℝ}(ep:0<ε)(z:WeightCone n)(nz:C.coefficient i Q ε z≠0):‖Q z‖≤(1+‖Q‖)*ε:=by
  by_contra! large
  apply nz;apply integral_eq_zero_of_ae;filter_upwards with u
  by_contra ne
  have kn:(standard n).f u≠0:=left_ne_zero_of_mul ne
  let y:=z-ε • u
  have inside:(realRows L.frame).toContinuousLinearMap y∈patch C.walls i.val.1.val:=by
    by_contra h;apply ne;change (standard n).f u*Density.raw _ _ _ _ _ _ y=0;rw [Density.raw,if_neg h,mul_zero]
  have norm:normal.f (ε⁻¹ • Q y)≠0:=by
    intro h;apply ne;change (standard n).f u*Density.raw _ _ _ _ _ _ y=0;rw [Density.raw,if_pos inside,h,mul_zero,mul_zero]
  have ny:=normal.support _ norm
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ep),←div_eq_inv_mul] at ny
  have yn:‖Q y‖≤ε:=by simpa only [one_mul] using (div_le_iff₀ ep).mp ny
  have un:‖Q u‖≤‖Q‖:= (Q.le_opNorm u).trans (by simpa using mul_le_mul_of_nonneg_left ((standard n).support _ kn) (norm_nonneg Q))
  apply large.not_ge
  calc ‖Q z‖=‖Q y+ε • Q u‖:=by rw [←map_smul,←map_add];simp [y]
       _≤‖Q y‖+ε*‖Q u‖:=by simpa [norm_smul,Real.norm_eq_abs,abs_of_pos ep] using norm_add_le (Q y) (ε • Q u)
       _≤(1+‖Q‖)*ε:=by nlinarith [mul_le_mul_of_nonneg_left un ep.le]
end EAC.ResultI.StrictCone.Newton16
end
