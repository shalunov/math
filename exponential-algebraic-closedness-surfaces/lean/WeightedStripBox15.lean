module
public import WeightedRegularArea15
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace EAC.ResultI.Weighted15

def stripRect (R h:ℝ):Set ℂ:=Complex.measurableEquivRealProd ⁻¹' (Icc (-R) R ×ˢ Icc (-h) h)

theorem stripRect_meas (R h:ℝ):MeasurableSet (stripRect R h):=Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc)

theorem stripRect_volume (R h:ℝ):volume (stripRect R h)=ENNReal.ofReal (2*R)*ENNReal.ofReal (2*h):=by
  rw [stripRect,Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  change ((volume:Measure ℝ).prod volume) (_ ×ˢ _)=_
  rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc];simp [two_mul]

def stripBox {e:ℕ} (K:Finset (Fin e)) (R C ε:ℝ):Set (Vec e):=
  Set.pi univ (fun i=>stripRect R (if i∈K then C*ε else R))

theorem stripBox_meas {e:ℕ} (K:Finset (Fin e)) (R C ε:ℝ):MeasurableSet (stripBox K R C ε):=
  MeasurableSet.pi (to_countable _) (fun i _=>stripRect_meas _ _)

def stripBoxConst {e:ℕ} (K:Finset (Fin e)) (R C:ℝ):ℝ≥0∞:=
  ∏i:Fin e,ENNReal.ofReal (2*R)* (if i∈K then ENNReal.ofReal (2*C) else ENNReal.ofReal (2*R))

theorem stripBox_volume {e:ℕ} (K:Finset (Fin e)) (R:ℝ) {C:ℝ} (cp:0≤C) (ε:ℝ):
    volume (stripBox K R C ε)=stripBoxConst K R C*(ENNReal.ofReal ε)^K.card:=by
  rw [stripBox,volume_pi_pi];simp_rw [stripRect_volume]
  let u:Fin e→ℝ≥0∞:=fun i=>ENNReal.ofReal (2*R)*(if i∈K then ENNReal.ofReal (2*C) else ENNReal.ofReal (2*R))
  have change' (i:Fin e):ENNReal.ofReal (2*R)*ENNReal.ofReal (2*(if i∈K then C*ε else R))=u i*(if i∈K then ENNReal.ofReal ε else 1):=by
    by_cases hi:i∈K
    · simp only [u,hi,if_true,←mul_assoc,ENNReal.ofReal_mul (by positivity:0≤2*C)]
    · simp [u,hi]
  simp_rw [change',Finset.prod_mul_distrib,Finset.prod_ite_mem];simp [u,stripBoxConst]

theorem stripBoxConst_ne_top {e:ℕ} (K:Finset (Fin e)) (R C:ℝ):stripBoxConst K R C≠⊤:=by
  unfold stripBoxConst
  apply ENNReal.prod_ne_top
  intro i _;apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  split <;> exact ENNReal.ofReal_ne_top
end EAC.ResultI.Weighted15
end
