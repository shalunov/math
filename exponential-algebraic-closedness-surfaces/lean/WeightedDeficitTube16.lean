module
public import WeightedDeficitNet16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
theorem tube_payment {Y S:Set Plane}(μ:Measure Plane){r δ:ℝ}{E:Finset Plane}
    (setEq:(E:Set Plane)=Y){c K b:ℝ≥0∞}
    (cnt:(E.card:ℝ≥0∞)*(ENNReal.ofReal (r^2)*ballPay)≤c*K)
    (near:∀x∈S,∃y∈Y,dist x y≤δ)(localCost:∀y∈Y,μ (S∩closedBall y δ)≤b):
    μ S*(ENNReal.ofReal (r^2)*ballPay)≤b*(c*K):=by
  have bd:=net_measure μ S E δ b (fun x m=>by obtain ⟨y,ym,d⟩:=near x m;exact ⟨y,show y∈(E:Set Plane) from setEq.symm ▸ ym,d⟩)
    (fun y ym=>localCost y (setEq ▸ ym))
  calc _≤(E.card*b)*(ENNReal.ofReal (r^2)*ballPay):=mul_le_mul_left bd _
       _=b*(E.card*(ENNReal.ofReal (r^2)*ballPay)):=by ring
       _≤_:=mul_le_mul_right cnt _
end EAC.ResultI.Weighted15.Divisor16
end
