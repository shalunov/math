module
public import WeightedPhysicalRootGrid16
public import WeightedSameApertureControl16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
theorem net_measure {X:Type*}[PseudoMetricSpace X][MeasurableSpace X](μ:Measure X)(S:Set X)(E:Finset X)(r:ℝ)(H:ℝ≥0∞)
    (covers:∀p∈S,∃j∈E,dist p j≤r)(bound:∀j∈E,μ (S∩closedBall j r)≤H):
    μ S≤E.card*H:=by
  calc _≤μ (⋃j∈E,S∩closedBall j r):=measure_mono (by intro p pm;obtain ⟨j,m,h⟩:=covers p pm;exact mem_iUnion₂.mpr ⟨j,m,pm,h⟩)
       _≤∑j∈E,μ (S∩closedBall j r):=measure_biUnion_finset_le _ _
       _≤∑_j∈E,H:=Finset.sum_le_sum bound
       _=_:=by simp
abbrev ballPay:ℝ≥0∞:=ENNReal.ofReal (2*Real.pi)*volume (ball (0:ℂ) 1)
theorem root_budget {r ρ:ℝ}(rp:0<r)(Rp:0<ρ)(small:r≤ρ){k d j t:ℕ}
    (cuts:(j:ℝ)≤t*k*(2+d*(4*ρ)/r)):
    (j:ℝ≥0∞)*ENNReal.ofReal (r^2)≤t*ENNReal.ofReal (ρ^2)*ENNReal.ofReal (r/ρ)*ENNReal.ofReal ((k:ℝ)*(2+4*d)):=by
  have h:(j:ℝ)*r^2≤t*ρ^2*(r/ρ)*(k*(2+4*d)):=by
    calc (j:ℝ)*r^2≤(t*k*(2+d*(4*ρ)/r))*r^2:=mul_le_mul_of_nonneg_right cuts (sq_nonneg _)
         _=(t*k*r)*(2*r+4*d*ρ):=by field_simp <;> ring
         _≤(t*k*r)*(2*ρ+4*d*ρ):=by gcongr
         _=t*ρ^2*(r/ρ)*(k*(2+4*d)):=by field_simp <;> ring
  calc _=ENNReal.ofReal ((j:ℝ)*r^2):=by rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
       _≤_:=ENNReal.ofReal_le_ofReal h
       _=_:=by simp only [ENNReal.ofReal_mul (by positivity : 0≤(t:ℝ)*ρ^2*(r/ρ)),ENNReal.ofReal_mul (by positivity : 0≤(t:ℝ)*ρ^2),ENNReal.ofReal_mul (by positivity : 0≤(t:ℝ)),ENNReal.ofReal_natCast]
theorem bad_net_cost {r ρ:ℝ}(rp:0<r)(Rp:0<ρ)(small:r≤ρ)(μ:Measure Plane){S:Set Plane}{E J:Finset Plane}
    {t k d:ℕ}{C K H a b:ℝ≥0∞}
    (tb:(t:ℝ≥0∞)*(ENNReal.ofReal (ρ^2)*ballPay)≤C*a)
    (eb:(E.card:ℝ≥0∞)*(ENNReal.ofReal (r^2)*ballPay)≤K*b)
    (jb:(J.card:ℝ)≤t*k*(2+d*(4*ρ)/r))(covers:∀x∈S,∃p∈E∪J,dist x p≤6*r)
    (bm:∀p∈E∪J,μ (S∩closedBall p (6*r))≤H*ENNReal.ofReal r):
    μ S*(ENNReal.ofReal r*ballPay)≤H*(K*b+(C*a)*ENNReal.ofReal (r/ρ)*ENNReal.ofReal ((k:ℝ)*(2+4*d))):=by
  let r':=ENNReal.ofReal r;let R':=ENNReal.ofReal ρ
  have e:(ENNReal.ofReal r)^2=ENNReal.ofReal (r^2):=(ENNReal.ofReal_pow rp.le _).symm
  have nc:((E∪J).card:ℝ≥0∞)≤E.card+J.card:=by exact_mod_cast Finset.card_union_le E J
  have main:μ S≤(E.card+J.card)*(H*r'):=by
    apply (net_measure μ S _ _ _ covers bm).trans;gcongr
  have jl:(J.card:ℝ≥0∞)*(ENNReal.ofReal (r^2)*ballPay)≤C*a*ENNReal.ofReal (r/ρ)*ENNReal.ofReal ((k:ℝ)*(2+4*d)):=by
    calc _=(J.card*ENNReal.ofReal (r^2))*ballPay:=by ring
         _≤(t*ENNReal.ofReal (ρ^2)*ENNReal.ofReal (r/ρ)*ENNReal.ofReal ((k:ℝ)*(2+4*d)))*ballPay:=mul_le_mul_left (root_budget rp Rp small jb) _
         _=(t*(ENNReal.ofReal (ρ^2)*ballPay))*ENNReal.ofReal (r/ρ)*ENNReal.ofReal ((k:ℝ)*(2+4*d)):=by ring
         _≤_:=by gcongr
  calc _≤((E.card+J.card)*(H*r'))*(r'*ballPay):=by gcongr
       _=H*(E.card*(ENNReal.ofReal (r^2)*ballPay)+J.card*(ENNReal.ofReal (r^2)*ballPay)):=by unfold r';rw [←e];ring
       _≤_:=by gcongr
end EAC.ResultI.Weighted15.Divisor16
end
