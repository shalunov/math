module
public import ECCountPaidParametricTail16
public import WeightedMovingAction16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
def deficitSet (T:Set Plane)(g:Plane→ℂ)(H:Plane→ℝ)(D ε:ℝ):Set Plane:=
  {q|q∈T ∧ ‖g q‖≤exp (D*(H q-ε))}
theorem deficitSet_measurable {T:Set Plane}(tm:MeasurableSet T){g:Plane→ℂ}{H:Plane→ℝ}
    (cg:ContinuousOn g T)(ch:ContinuousOn H T)(D ε:ℝ):MeasurableSet (deficitSet T g H D ε):=by
  classical
  let a:=T.piecewise (fun q=>‖g q‖) 0
  let b:=T.piecewise (fun q=>exp (D*(H q-ε))) 0
  have ca:Measurable a:=cg.norm.measurable_piecewise continuousOn_const tm
  have cb:Measurable b:=((continuous_exp.comp_continuousOn (continuousOn_const.mul (ch.sub continuousOn_const)))).measurable_piecewise continuousOn_const tm
  have eq:deficitSet T g H D ε=T∩{q|a q≤b q}:=by
    ext q;by_cases qm:q∈T <;> simp [deficitSet,a,b,qm]
  rw [eq];exact tm.inter (measurableSet_le ca cb)
theorem deficit_payment_fields {T:Set Plane}{g:Plane→ℂ}{H:Plane→ℝ}{χ:Plane→ℝ}{D ε b:ℝ}
    (sub:tsupport χ⊆T)(bd:∀q∈T,-b≤H q)(big:1≤D)(e:ε≤1):
    deep (-(b+2)*D) g χ⊆deficitSet T g H D ε ∧
      (∀q∈T,q∉deficitSet T g H D ε→exp (D*(H q-ε))≤‖g q‖):=by
  constructor
  · rintro q ⟨h,low⟩;have qt:=sub h;refine ⟨qt,low.trans (exp_le_exp.mpr ?_)⟩
    have va:=mul_le_mul_of_nonneg_right (bd q qt) (zero_le_one.trans big)
    have vb:=mul_le_mul_of_nonneg_right e (zero_le_one.trans big)
    nlinarith
  · intro q qt notin;by_contra! lh;exact notin ⟨qt,lh.le⟩
theorem measurable_height_extension {T:Set Plane}(tm:MeasurableSet T){H:Plane→ℝ}(ch:ContinuousOn H T):
    ∃H':Plane→ℝ,Measurable H'∧EqOn H' H T:=by
  classical
  exact ⟨T.piecewise H 0,ch.measurable_piecewise continuousOn_const tm,fun x hx=>piecewise_eq_of_mem _ _ _ hx⟩
end EAC.ResultI.Weighted15.Divisor16
end
