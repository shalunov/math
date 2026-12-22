module
public import WeightedHolomorphicStrip15
public import Mathlib.MeasureTheory.Integral.MeanInequalities
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Function ENNReal
namespace EAC.ResultI.Weighted15

theorem atlas_cauchy {X:Type*} [MeasurableSpace X] (μ:ℕ→Measure X) (u v:ℕ→X→ℝ≥0∞)
    (um:∀i,AEMeasurable (u i) (μ i)) (vm:∀i,AEMeasurable (v i) (μ i)):
    (∑'i,∫⁻x,u i x*v i x ∂μ i)≤
      (∑'i,∫⁻x,(u i x)^2 ∂μ i)^(1/2:ℝ)*(∑'i,∫⁻x,(v i x)^2 ∂μ i)^(1/2:ℝ):=by
  let σ:=Measure.sum (fun i=>(μ i).map (Prod.mk i))
  let U:ℕ×X→ℝ≥0∞:=fun z=>u z.1 z.2
  let V:ℕ×X→ℝ≥0∞:=fun z=>v z.1 z.2
  have aux (g:ℕ×X→ℝ≥0∞):(∫⁻z,g z ∂σ)=∑'i,∫⁻x,g (i,x) ∂μ i:=by
    rw [show (∫⁻z,g z ∂σ)=_ from lintegral_sum_measure ..]
    exact tsum_congr fun i=>(measurableEmbedding_prodMk_left i).lintegral_map g
  have mU:AEMeasurable U σ:=aemeasurable_sum_measure_iff.mpr fun i=>(measurableEmbedding_prodMk_left i).aemeasurable_map_iff.mpr (um i)
  have mV:AEMeasurable V σ:=aemeasurable_sum_measure_iff.mpr fun i=>(measurableEmbedding_prodMk_left i).aemeasurable_map_iff.mpr (vm i)
  have h:=ENNReal.lintegral_mul_le_Lp_mul_Lq σ Real.HolderConjugate.two_two mU mV
  simpa only [aux,U,V,Pi.mul_apply,ENNReal.rpow_two] using h

theorem strip_geometric_mean {X:Type*} [MeasurableSpace X] (μ:ℕ→Measure X) (u v:ℕ→X→ℝ≥0∞)
    (um:∀i,AEMeasurable (u i) (μ i)) (vm:∀i,AEMeasurable (v i) (μ i))
    (d:ℕ) {ε A B:ℝ≥0∞} (ep:ε≠0) (fin:ε≠⊤)
    (sq₁:(∑'i,∫⁻x,(u i x)^2 ∂μ i)≤A*ε^(d+1)) (sq₂:(∑'i,∫⁻x,(v i x)^2 ∂μ i)≤B*ε^d):
    (ε^((-(d+1):ℝ)))*(∑'i,∫⁻x,u i x*v i x ∂μ i) ≤ (A*B)^(1/2:ℝ)*ε^(-(1/2):ℝ):=by
  have cs:=atlas_cauchy μ u v um vm
  have hm: (∑'i,∫⁻x,u i x*v i x ∂μ i) ≤ (A*ε^(d+1))^(1/2:ℝ)*(B*ε^d)^(1/2:ℝ):=
    cs.trans (mul_le_mul' (ENNReal.rpow_le_rpow sq₁ (by norm_num)) (ENNReal.rpow_le_rpow sq₂ (by norm_num)))
  apply (mul_le_mul' (le_refl (ε^((-(d+1):ℝ)))) hm).trans_eq
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2)]
  rw [←ENNReal.rpow_natCast ε (d+1),←ENNReal.rpow_natCast ε d,←ENNReal.rpow_mul,←ENNReal.rpow_mul]
  calc
    _ = (A^(1/2:ℝ)*B^(1/2:ℝ))*(ε^((-(d+1):ℝ))*ε^(((d+1:ℕ):ℝ)*(1/2))*ε^((d:ℝ)*(1/2))):=by ac_rfl
    _ = _:=by rw [←ENNReal.rpow_add _ _ ep fin,←ENNReal.rpow_add _ _ ep fin];push_cast;ring_nf
end EAC.ResultI.Weighted15
end
