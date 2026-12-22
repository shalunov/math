module
public import WeightedPositiveFrame15
public import WeightedStripBox15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Fan
theorem shifted_tube_integral (u:Vec 2) (r ε c:ℝ) (rp:0<r) (ep:0<ε)
    (f:Vec 2→ℝ) (integ:Integrable f volume) (nonn:∀x,0≤f x)
    (bd:∀w∈stripBox Finset.univ r r ε,c/ε^2≤f (u+w)):
    (stripBoxConst (e:=2) Finset.univ r r).toReal*c≤∫x,f x:=by
  let K:=stripBox (e:=2) Finset.univ r r ε
  let B:=stripBoxConst (e:=2) Finset.univ r r
  have vol:volume K=B*ENNReal.ofReal ε^2:=by
    simpa only [K,B,Finset.card_univ,Fintype.card_fin] using stripBox_volume (e:=2) Finset.univ r rp.le ε
  have fin:volume K≠⊤:=by rw [vol];exact ENNReal.mul_ne_top (stripBoxConst_ne_top (e:=2) Finset.univ r r) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have ii:Integrable (fun w=>f (u+w)) volume:=(measurePreserving_add_left volume u).integrable_comp_of_integrable integ
  have mono:=setIntegral_mono_on (μ:=volume) (integrableOn_const (C:=c/ε^2) fin) ii.integrableOn (stripBox_meas (e:=2) Finset.univ r r ε) bd
  rw [setIntegral_const,smul_eq_mul,Measure.real,vol,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal ep.le] at mono
  have le:=mono.trans (setIntegral_le_integral ii (ae_of_all _ (fun w=>nonn (u+w))))
  rw [integral_add_left_eq_self] at le
  have cancel:B.toReal*ε^2*(c/ε^2)=B.toReal*c:=by field_simp
  rwa [cancel] at le

theorem strip_constant_pos (r:ℝ) (rp:0<r):0<(stripBoxConst (e:=2) Finset.univ r r).toReal:=by
  apply ENNReal.toReal_pos _ (stripBoxConst_ne_top (e:=2) Finset.univ r r)
  dsimp [stripBoxConst];apply Finset.prod_ne_zero_iff.mpr;intro i hi
  simp only [Finset.mem_univ,if_true];exact mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
end EAC.ResultI.Weighted15.Fan
end
