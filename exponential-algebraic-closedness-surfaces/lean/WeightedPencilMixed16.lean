module
public import WeightedPlanePolar16
@[expose] public section
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
open Set Filter Topology Function MeasureTheory Complex
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Fan
theorem transverse_levi {h:Plane→ℝ}{x:Plane}(hs:ContDiffAt ℝ 2 h x)(c d:ℂ):
    (curveLevi h x (-d,1):ℂ)=levi4 h x a1 a1-conj d*levi4 h x a1 a0-
      d*levi4 h x a0 a1+d*conj d*levi4 h x a0 a0:=by
  rw [←selfLevi hs]
  simp only [complex_read hs c,Fin.sum_univ_four,a0,a1,read,mul_zero,mul_one,zero_add,add_zero,
    map_one,map_add,map_neg,mul_one]
  ring
theorem mixed_pencils {f h:Plane→ℝ}{x:Plane}(fs:ContDiffAt ℝ 2 f x)(hs:ContDiffAt ℝ 2 h x)(c:ℂ):
    mixedLevi f h x a0 a1= (∑j:Fin 4,coeff c f x j*curveLevi h x (-(steps c j),1):ℝ):=by
  simp only [mixedLevi,complex_read fs c,Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul,transverse_levi hs c,
    Fin.sum_univ_four,a0,a1,read,mul_zero,mul_one,add_zero,zero_add,map_one]
  ring
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
