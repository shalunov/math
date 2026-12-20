module

public import SKR102OriginalMarkedClockBound
public import SKR102SameOriginalMarkedAttachment
public import SKR102DirectFixedMarkedCap
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral ProbabilityTheory
open scoped ENNReal Topology Classical
namespace SK

set_option maxHeartbeats 1500000
local instance r102FixedMarkedUnitCirclePositive : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Exact same marked original supported phase, without an additional
GridGood hypothesis: original support proves the covariance bound,
its actual stationary representative provides the same retained clock,
and pressure/thermal words are evaluated at the exact same physical
diagonal before the priced scalar top is capped. -/
theorem r102_actual_fixed_marked_folded_cap
    {Γ β : ℝ} (hg : 0<Γ) (hb : 0<β) {K Y : Kern} (hK : positiveClock K)
    (hRP : R102MarkedFiniteHalfReflection Γ β 0 K)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg.le hb 0 K (i k)) atTop (𝓝 ρ))
    (uniq : ∀ Z∈optimizerSet β (physicalF Γ β) K,Z=Y)
    (F : C(AddCircle (1:ℝ),ℝ)) (hEven : ∀ v,F (-v)=F v)
    (hF : (fun v:ℝ×ℝ=>F ((v.2:AddCircle (1:ℝ))-(v.1:AddCircle (1:ℝ))))=ᵐ[clock2] Y)
    (hOff : ∀ᵐ x ∂ρ.toMeasure,∀ j l : ℕ,j≠l→x.1 (j,l)=cloneStaticProjection hb (x.1 (j,l)))
    (hStatic : RayPhysicalStatic Γ β K) (j : ℕ)
    (hThermal : R102PrimalMarkedThermalWords (Γ:=Γ) hb K ρ j) :
    ∃ (α : ProbabilityMeasure ↥Band) (z : ↥Band),
      AdmissibleTop hb Y α.toMeasure z ∧
      continuumPrice Γ β (shiftedMark (β^2/4) K Y) α.toMeasure =
        physicalF Γ β (shiftedMark (β^2/4) K Y) ∧
      z.val≤r102MarkedOrdinaryLag β F (β/2) ∧
      (∀ t∈Icc (0:ℝ) β, z.val≤r102MarkedOrdinaryLag β F t) ∧
      ∀ t∈Icc (0:ℝ) 1,|F (t:AddCircle (1:ℝ))|≤1 := by
  let f := fun v:ℝ×ℝ=>F ((v.2:AddCircle (1:ℝ))-(v.1:AddCircle (1:ℝ)))
  have hc : Continuous f :=
    F.continuous.comp (((AddCircle.continuous_mk' (1:ℝ)).comp continuous_snd).sub
      ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst))
  have hSupport : ∀ᵐ x ∂ρ.toMeasure,x∈ρ.toMeasure.support := Measure.support_mem_ae
  obtain ⟨x,hx,hd⟩ := (hSupport.and
    (r102_actual_fixed_mark_retained_diagonal_of_unique hg.le hb N hN i hρ uniq)).exists
  have b : ∀ t∈Icc (0:ℝ) 1,|F (t:AddCircle (1:ℝ))|≤1 := by
    have rep : f=ᵐ[clock2] x.1 (0,0) := by rw [hd 0]; exact hF
    have b₀ := r102_original_marked_support_rep_bound hρ hx 0 f hc ‖F‖
      (fun v=>by rw [←Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm _ _) rep
    intro t ht
    have be := b₀ (0,t) ⟨⟨le_rfl,zero_le_one⟩,ht⟩
    simpa only [f,AddCircle.coe_zero,sub_zero] using be
  let H := r102MarkedOrdinaryLag β F
  have hClock := r102_actual_fixed_mark_clock hg.le hb N hN i hρ uniq F hEven hF b hOff
  obtain ⟨α,z,hTop,hPrice,hMid⟩ :=
    r102_original_fixed_unique_marked_cap_of_thermal hg hb hK hRP N hN i hρ uniq H hClock hStatic j hThermal
  obtain ⟨x,g⟩ :=
    (clone_primal_marked_group_geometry hRP hN hρ (fun _ _=>H) hClock).exists
  let s := cloneActualDualRadius hb x j
  have hR : HankelPositive β (fun t=>H t-s) := (g j).2.2.2.1
  have hSym (t : ℝ) (_ : t∈Icc (0:ℝ) β) : H (β-t)-s=H t-s := by
    rw [show H (β-t)=H t from r102_marked_ordinary_lag_fold hb F hEven t]
  refine ⟨α,z,hTop,hPrice,hMid,(fun t ht=>?_),b⟩
  have hm := midpoint_minimum_of_reflection_symm hR hSym ht
  change H (β/2)-s≤H t-s at hm
  change z.val≤H (β/2) at hMid
  change z.val≤H t
  linarith only [hMid,hm]

end SK
end
#print axioms SK.r102_actual_fixed_marked_folded_cap
