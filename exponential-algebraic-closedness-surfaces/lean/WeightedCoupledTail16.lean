module
public import WeightedDeficitTube16
public import WeightedMovingPLCost16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
def PatchBank.tailMeasure {f:Plane→ℂ}{S:Set Plane}(B:PatchBank f S)(χ:Plane→ℝ)(g:Plane→ℂ)(r:ℝ):Measure Plane:=
  B.area + ENNReal.ofReal r • B.darg χ g
theorem PatchBank.tail_apply {f:Plane→ℂ}{S:Set Plane}(B:PatchBank f S)(χ:Plane→ℝ)(g:Plane→ℂ)(r:ℝ)(Z:Set Plane):
    B.tailMeasure χ g r Z=B.area Z+ENNReal.ofReal r*B.darg χ g Z:=by simp [tailMeasure]
theorem PatchBank.tail_supported {f:Plane→ℂ}{S:Set Plane}(B:PatchBank f S)(χ:Plane→ℝ)(g:Plane→ℂ)(r:ℝ){Z:Set Plane}(zm:MeasurableSet Z):
    B.tailMeasure χ g r Z=B.tailMeasure χ g r (Z∩S):=by
  have sm:MeasurableSet S:=B.total ▸ MeasurableSet.iUnion B.measurable
  rw [B.tail_apply,B.tail_apply]
  congr 1
  · exact B.density_on _ zm (zm.inter sm) (by simp)
  · congr 1;exact B.density_on _ zm (zm.inter sm) (by simp)
theorem ballPay_pos : 0<ballPay:=by exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) (measure_ball_pos volume (0:ℂ) zero_lt_one).ne')
theorem ballPay_fin : ballPay≠⊤:=by
  unfold ballPay;apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top (isCompact_closedBall (0:ℂ) 1).measure_ne_top (measure_mono ball_subset_closedBall)
theorem coupled_tail_bound {f g:Plane→ℂ}{S T E Bad Y:Set Plane}(B:PatchBank f S)(χ:Plane→ℝ)
    (em:MeasurableSet E)(sub:E∩S⊆Bad∪T){r δ:ℝ}(rp:0<r)(dp:0≤δ)(small:δ≤r)
    {α β C K:ℝ≥0∞}{N:Finset Plane}(nr:(N:Set Plane)=Y)
    (old:B.tailMeasure χ g r Bad*(ENNReal.ofReal r*ballPay)≤ENNReal.ofReal r*C)
    (roots:(N.card:ℝ≥0∞)*(ENNReal.ofReal (r^2)*ballPay)≤K)
    (near:∀p∈T,∃q∈Y,dist p q≤δ)
    (loc:∀q∈Y,B.area (T∩closedBall q δ)≤α*(ENNReal.ofReal δ)^2 ∧ B.darg χ g (T∩closedBall q δ)≤β*ENNReal.ofReal δ):
    B.tailMeasure χ g r E*ballPay≤C+(α+β)*ENNReal.ofReal (δ/r)*K:=by
  let μ:=B.tailMeasure χ g r
  let r':=ENNReal.ofReal r;let d':=ENNReal.ofReal δ
  have rn:r'≠0:=ENNReal.ofReal_ne_zero_iff.mpr rp
  have rf:r'≠⊤:=ENNReal.ofReal_ne_top
  have rat:ENNReal.ofReal (δ/r)*r'=d':=by
    rw [←ENNReal.ofReal_mul (by positivity :0≤δ/r),div_mul_cancel₀ _ rp.ne']
  have bd:μ Bad*ballPay≤C:=by
    have h:μ Bad*ballPay*r'≤C*r':=by calc _=μ Bad*(r'*ballPay):=by ring
                                             _≤_:=old
                                             _=_:=mul_comm ..
    exact (ENNReal.mul_le_mul_iff_left rn rf).mp h
  have new:=tube_payment μ nr (c:=1) (K:=K) (by simpa using roots) near (b:=(α+β)*r'*d') (by
    intro q qm;rw [show μ=B.tailMeasure χ g r from rfl,B.tail_apply]
    obtain ⟨aq,bq⟩:=loc q qm
    calc _≤α*d'^2+r'*(β*d'):=add_le_add aq (mul_le_mul_right bq _)
         _≤α*(d'*r')+r'*(β*d'):=by rw [sq];gcongr;exact ENNReal.ofReal_le_ofReal small
         _=_:=by ring)
  have nd:μ T*ballPay≤(α+β)*ENNReal.ofReal (δ/r)*K:=by
    have nr2:r'^2≠0:=pow_ne_zero _ rn
    have fin:r'^2≠⊤:=by finiteness
    apply (ENNReal.mul_le_mul_iff_left nr2 fin).mp
    calc μ T*ballPay*r'^2=μ T*(ENNReal.ofReal (r^2)*ballPay):=by rw [ENNReal.ofReal_pow rp.le];ring
         _≤_:=new
         _=(α+β)*ENNReal.ofReal (δ/r)*K*r'^2:=by rw [one_mul,←rat];ring
  rw [B.tail_supported χ g r em]
  calc μ (E∩S)*ballPay≤(μ Bad+μ T)*ballPay:=mul_le_mul_left ((measure_mono sub).trans (measure_union_le ..)) _
       _≤_:=by rw [add_mul];exact add_le_add bd nd
end EAC.ResultI.Weighted15.Divisor16
end
