module
public import ECCountActualClockRead16
public import WeightedPolynomialNull15
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Metric MeasureTheory
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Normal14 Phase15
theorem polynomial_floor {d:ℕ}(f:BP (d+1))(nz:f≠0):
    ∃l:ℕ,∃lead:BP d,lead≠0 ∧∀y:Vec d,MvPolynomial.eval y lead≠0→
      ∀ᶠt:ℂ in 𝓝 0,‖MvPolynomial.eval y lead‖/2*‖t‖^l≤‖MvPolynomial.eval (Fin.cons t y) f‖:=by
  let Q:=MvPolynomial.finSuccEquiv ℂ d f
  have nn:Q≠0:=(MvPolynomial.finSuccEquiv ℂ d).map_ne_zero_iff.mpr nz
  obtain ⟨B,eq,nd⟩:=Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nn 0
  simp only [Polynomial.C_0,sub_zero] at eq nd
  have ln:B.coeff 0≠0:=fun z=>nd (X_dvd_iff.mpr z)
  refine ⟨Q.rootMultiplicity 0,B.coeff 0,ln,?_⟩
  intro y yn
  have value:height B (y,0)=MvPolynomial.eval y (B.coeff 0):=by simp [height,spec,←Polynomial.coeff_zero_eq_eval_zero]
  have co:ContinuousAt (fun t:ℂ=>‖height B (y,t)‖) 0:=(analytic_height B (y,0)).continuousAt.comp (continuousAt_const.prodMk continuousAt_id) |>.norm
  have pos:0<‖MvPolynomial.eval y (B.coeff 0)‖:=norm_pos_iff.mpr yn
  have near:∀ᶠt:ℂ in 𝓝 0,‖MvPolynomial.eval y (B.coeff 0)‖/2<‖height B (y,t)‖:=
    co.eventually (lt_mem_nhds (by change _<‖height B (y,0)‖;rw [value];linarith))
  filter_upwards [near] with t ht
  rw [←split_height f y t];change _≤‖height Q (y,t)‖
  conv_rhs=>rw [eq]
  simp only [height,spec,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,norm_mul,norm_pow]
  rw [mul_comm];exact mul_le_mul_of_nonneg_left ht.le (pow_nonneg (norm_nonneg _) _)
end EAC.ResultI.Weighted15.Block16
end
