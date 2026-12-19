module
public import Sample
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

namespace EndData
variable {ι : Type} [Fintype ι] [Nonempty ι] (E : EndData ι)

/-- The analytic lower bound on an end. Distinct zeros lie in a single
dyadic annulus in the uniformizer, for all sufficiently small radii. -/
theorem many_small :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ s : Finset ℂ,
      c ≤ r^E.d * s.card ∧ ∀ z ∈ s, r/2 < ‖z‖ ∧ ‖z‖ < r ∧ E.g z = 0 := by
  classical
  obtain ⟨M,_,hM,hb⟩ := E.uniform_growth
  obtain ⟨w,t,hl,hu,ht,hw,c,hc,hv⟩ := E.sample M hM
  have hw' : w ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨C,hC,hh⟩ := E.hole hw' hw
  have hp : 0 < (2+2*C)*(Fintype.card ι:ℝ) := by positivity
  refine ⟨c/((2+2*C)*Fintype.card ι),div_pos hc hp,?_⟩
  filter_upwards [hb,hv,hh,E.on_disks hl hu,self_mem_nhdsWithin] with r hr hr' hz hd hr₀
  change 0 < r at hr₀
  obtain ⟨h0,h1,h2,hx⟩ := hr'
  have hB (z : ℂ) (h : ‖z‖ = 2) : ‖E.sliceAt w r z‖ ≤ Real.exp (E.boundAt M r) :=
    hr _ (shift_mem hl hu (by linarith : ‖z‖ < 3))
  obtain ⟨s,hs,hcard⟩ := zero_count ht hC hd.1 hB h0 h1 h2 hz hd.2 Fintype.card_pos
  refine ⟨s.image (chart w r),?_,?_⟩
  · rw [Finset.card_image_of_injective _ (chart_inj hr₀ w)]
    apply (div_le_iff₀ hp).mpr
    exact hx.trans ((mul_le_mul_of_nonneg_left hcard (pow_nonneg hr₀.le _)).trans (le_of_eq (by ring)))
  · intro z h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    have he := chart_annulus hl hu hr₀ ((mem_ball_zero_iff.mp
      (hs y hy).1).trans (by norm_num : (1:ℝ) < 3))
    exact ⟨he.1,he.2,(hs y hy).2⟩

/-- TeX 368–443 after grouping by principal part, in the paper's
reciprocal parameter. No growth or counting premise. -/
theorem many :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∃ s : Finset ℂ,
      c*T^E.d ≤ s.card ∧ ∀ z ∈ s, T < ‖z‖ ∧ ‖z‖ < 2*T ∧ E.g z⁻¹ = 0 := by
  classical
  obtain ⟨c,hc,h⟩ := E.many_small
  refine ⟨c,hc,?_⟩
  filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually h,eventually_gt_atTop 0] with T hs ht
  obtain ⟨s,hc',hz⟩ := hs
  refine ⟨s.image Inv.inv,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inv_injective]
    rw [inv_pow,inv_mul_eq_div] at hc'
    exact (le_div_iff₀ (pow_pos ht _)).mp hc'
  · intro z hz'
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz'
    obtain ⟨h₁,h₂,he⟩ := hz u hu
    have hn : 0 < ‖u‖ := lt_trans (by positivity) h₁
    rw [norm_inv,inv_inv]
    refine ⟨(lt_inv_comm₀ ht hn).mpr h₂,?_,he⟩
    rw [inv_lt_comm₀ hn (by positivity),mul_inv_rev,← div_eq_mul_inv]
    exact h₁
end EndData
end EAC.ResultI
end
