module

public import SKR102OriginalCanonicalClockJoined

@[expose] public section


noncomputable section
open Set Filter Topology MeasureTheory Marked
open scoped RealInnerProductSpace ENNReal
namespace SK
open SKCold SK.PhysicalRenewal.Mehl

/-- In the original same-bath loop, every strictly interior marked pair
with a strict principal separation is the literal RateP update at
its physical lag. The input is an arbitrary bounded continuous even
periodic physical bath, not necessarily a fixed point. No seam
extension and no many-spin selection enter this statement. -/
theorem original_generic_periodic_bath_marked_pair_to_RateP
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hg : 0<Γ) (hb : 0<β)
    (K : ColdIterBath) (hc : Continuous K.val) (hp : Function.Periodic K.val β)
    (he : Function.Even K.val) {D : Kern}
    (hD : r102CircleDyad β K.val =ᵐ[clock2] D)
    {a b : ℝ} (ha : a∈Ioo (0:ℝ) 1) (hB : b∈Ioo (0:ℝ) 1)
    (k : ℤ) (hδ : |β*(b-a)-β*(k:ℝ)|<β/2) :
    r102RingCov Γ β (ringField β 1 D) (a,b)=
      (physicalCircleUpdate prior hg hb K).val (β*(b-a)) := by
  let a' := β*a-β/2
  let b' := β*b-β/2
  let t := β*(b-a)
  have ht : b'-a'=t := by unfold a' b' t; ring
  have ha' : |a'|<β/2 := abs_lt.mpr
    ⟨by dsimp [a']; nlinarith [mul_pos hb ha.1],
     by dsimp [a']; nlinarith [(mul_lt_mul_iff_right₀ hb).mpr ha.2]⟩
  have hb' : |b'|<β/2 := abs_lt.mpr
    ⟨by dsimp [b']; nlinarith [mul_pos hb hB.1],
     by dsimp [b']; nlinarith [(mul_lt_mul_iff_right₀ hb).mpr hB.2]⟩
  have hδ' : |b'-a'-β*(k:ℝ)|<β/2 := by rw [ht]; exact hδ
  rw [original_exact_marked_stationary_pair_to_clock hg.le hb hc.measurable he hD
    (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hB)]
  rw [original_centered_continuous_bath_pair_eq_RateP prior hg hb hc zero_le_one K.property.2 ha' hb']
  rw [continuous_bath_centered_pair_translate_mod prior hg hb hc zero_le_one K.property.2 hp k ha' hb' hδ']
  rw [ht]
  have hPeriod : Function.Periodic (centeredPhysicalLag β) β := by
    intro s
    unfold centeredPhysicalLag
    rw [show (s+β)/β+1/2=s/β+1/2+(1:ℤ) by
      rw [add_div,div_self hb.ne']; push_cast; ring,Int.floor_add_intCast]
    push_cast
    ring
  have hcl : centeredPhysicalLag β t=t-β*(k:ℝ) := by
    have e : centeredPhysicalLag β (t-β*(k:ℝ))=centeredPhysicalLag β t := by
      rw [mul_comm β (k:ℝ)]
      exact hPeriod.sub_int_mul_eq k
    exact e.symm.trans (centeredPhysicalLag_eq hb hδ)
  change _=freeResponse (physicalLoopPrior μ β) (β/2) K.val
    (fun y=>signP y 0*signP y (centeredPhysicalLag β t))
  rw [hcl]

end SK
#print axioms SK.original_generic_periodic_bath_marked_pair_to_RateP
