module

public import SKR102DensePresentGenericFamily

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral
open scoped Topology RealInnerProductSpace
namespace SK
open SKPressureContact

/-- Full volume sequence, no subsequence-extraction hypotheses. The
 signed corrected secants bound the expected pairing in the actual
 disorder-averaged corrected Gibbs law at the very same genuine center.
 Each Hilbert test (not just the oscillator tests) has the claimed limit. -/
theorem r102_same_center_corrected_full_sequence
    {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) {K Y : Kern}
    (opt : Y∈optimizerSet β (physicalF Γ β) K) (J : Kern) :
    Tendsto (fun n=>r102AnnealedPhaseMeanTest n Γ β (-(β^2/4))
      (shiftedMark (β^2/4) K Y) J) atTop (𝓝 (inner ℝ J Y)) := by
  let X := shiftedMark (β^2/4) K Y
  let d := inner ℝ J Y
  let m := fun n=>r102AnnealedPhaseMeanTest n Γ β (-(β^2/4)) X J
  let F := physicalF Γ β
  let q := fun (n:ℕ) (Z:Kern)=>quenched n Γ β 1 (-(β^2/4)) Z
  have f := physicalF_exact hg hb
  have fq (Z : Kern) : Tendsto (fun n=>q n Z) atTop (𝓝 (F Z)) := by
    simpa only [q,correctedPressure,one_pow,one_mul,F] using f Z
  have g : HasDerivAt (fun t : ℝ=>X+t • J) J 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const J).const_add X
  have c : HasFDerivAt F (InnerProductSpace.toDual ℝ Kern Y) (X+(0:ℝ) • J) := by
    simpa only [F,zero_smul,add_zero,X] using contact_derivative hg hb f opt
  have cd : HasDerivAt (fun t : ℝ=>F (X+t • J)) d 0 := by
    have h := c.comp_hasDerivAt (0:ℝ) g
    rw [InnerProductSpace.toDual_apply_apply,real_inner_comm J Y] at h
    exact h
  have sup (t : ℝ) : ∀ᶠ n in atTop,t*m n≤q n (X+t • J)-q n X := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact r102_actual_finite_annealed_phase_support hg hb hn X J
  have slope (t : ℝ) : Tendsto (fun n=>t⁻¹*(q n (X+t • J)-q n X)) atTop
      (𝓝 (t⁻¹*(F (X+t • J)-F X))) := ((fq (X+t • J)).sub (fq X)).const_mul _
  change Tendsto m atTop (𝓝 d)
  apply tendsto_order.mpr
  constructor
  · intro lo hlo
    have sl : ∀ᶠ t : ℝ in 𝓝[<] 0,lo<t⁻¹*(F (X+t • J)-F X) := by
      simpa only [smul_eq_mul,zero_add,zero_smul,add_zero] using
        (cd.tendsto_slope_zero_left.eventually (lt_mem_nhds hlo))
    obtain ⟨t,ht,ss⟩ := (eventually_mem_nhdsWithin.and sl).exists
    have neg : t<0 := ht
    filter_upwards [(slope t).eventually (lt_mem_nhds ss),sup t] with n hn hs
    have k := mul_le_mul_of_nonpos_left hs (inv_nonpos.mpr neg.le)
    rw [←mul_assoc,inv_mul_cancel₀ neg.ne,one_mul] at k
    exact lt_of_lt_of_le hn k
  · intro hi hhi
    have sl : ∀ᶠ t : ℝ in 𝓝[>] 0,t⁻¹*(F (X+t • J)-F X)<hi := by
      simpa only [smul_eq_mul,zero_add,zero_smul,add_zero] using
        (cd.tendsto_slope_zero_right.eventually (gt_mem_nhds hhi))
    obtain ⟨t,ht,ss⟩ := (eventually_mem_nhdsWithin.and sl).exists
    have pos : 0<t := ht
    filter_upwards [(slope t).eventually (gt_mem_nhds ss),sup t] with n hn hs
    have k := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr pos.le)
    rw [←mul_assoc,inv_mul_cancel₀ pos.ne',one_mul] at k
    exact lt_of_le_of_lt k hn

/-- The corrected same-center sequence converges on the entire countable
 list at once in the product topology. The volume index is the same on
 each coordinate and there are no independent subsequences. -/
theorem r102_same_center_corrected_countable_join
    {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) {K Y : Kern}
    (opt : Y∈optimizerSet β (physicalF Γ β) K) (tests : ℕ→Kern) :
    Tendsto (fun n i=>r102AnnealedPhaseMeanTest n Γ β (-(β^2/4))
      (shiftedMark (β^2/4) K Y) (tests i)) atTop (𝓝 (fun i=>inner ℝ (tests i) Y)) :=
  tendsto_pi_nhds.mpr (fun i=>r102_same_center_corrected_full_sequence hg hb opt (tests i))

#print axioms r102_same_center_corrected_full_sequence
#print axioms r102_same_center_corrected_countable_join
end SK
