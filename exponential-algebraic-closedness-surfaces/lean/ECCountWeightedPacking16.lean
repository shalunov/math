module
public import ECCountOriginalTowerRead16
public import WeightedIntegratedCharge16
@[expose] public section
noncomputable section
open Set Algebra Matrix AddMonoidAlgebra MvPolynomial MeasureTheory Filter
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n k m:ℕ} {V:Set (Point n)} {R:Point n→Prop}

/-- Sliced root counts carry their true multiplicities. A point where the
test vanishes must be deep, so if the charged upper mass is strictly less
than the candidate lower mass, at least one original graph point serves R.
No transverse finite counting patch and no comparison of distinct roots
with intersection multiplicities is assumed. -/
theorem packing_serves {I:Type} [MeasurableSpace I](μ:Measure I)
    (mass residual:I→ℕ)(N B:ℕ)(h:(Coord n→ℂ)→ℂ)(P Q:Point n→Prop)
    (read:∀x:Vec n,x∈addClosure V→P (graph x)→Q (graph x)→
      h (coords (graph x))≠0→graph x∈V ∧ R (graph x))
    (bank:∀ᵐ a ∂μ,∃s t:ℕ,∃x:Fin s→Vec n,∃m:Fin s→ℕ,∃d:Fin t→ℕ,∃charge:Fin s→Fin t→Bool,
      ∃δ:ℝ,0≤δ ∧mass a=∑j,m j ∧residual a=∑i,d i ∧
      (∀j,x j∈addClosure V ∧P (graph (x j)) ∧Q (graph (x j))) ∧
      (∀j,‖h (coords (graph (x j)))‖≤δ→N≤∑i,if charge j i then d i else 0) ∧
      ∀i,(∑j,if charge j i then m j else 0)≤B)
    (gap:(B:ℝ≥0∞)*(∫⁻z,(residual z:ℝ≥0∞) ∂μ)<(N:ℝ≥0∞)*(∫⁻z,(mass z:ℝ≥0∞) ∂μ)):
    Served V R:=by
  by_contra ns
  apply (not_le_of_gt gap)
  apply EACJensen16.charge_over_slices μ mass residual N B
  filter_upwards [bank] with a data
  obtain ⟨s,t,x,m,d,charge,δ,dp,sm,sd,roots,many,few⟩:=data
  refine ⟨s,t,m,d,charge,sm,sd,?_,few⟩
  intro j
  rcases roots j with ⟨ad,p,q⟩
  have zero:h (coords (graph (x j)))=0:=by
    by_contra nz
    exact ns ⟨x j,read _ ad p q nz⟩
  exact many j (by simpa only [zero,_root_.norm_zero] using dp)
end EAC.ResultI.Weighted15.Block16
end

