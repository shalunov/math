module
public import SKStrictLastHeatGap
public import SKStrictScalarEndpoint
public import Mathlib.Topology.Order.Monotone

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ProbabilityTheory
namespace SK.ScalarCascade

/-- The full actual support dichotomy needed for the manuscript's
    strict slope argument, for any original limiting scalar law
    once its closed support T is identified. A missing predecessor
    is distinguished from a true contact at zero. -/
theorem scalar_top_cases {T : Set ℝ} (hClosed : IsClosed T) (hT : T⊆Icc (0:ℝ) 1)
    {q : ℝ} (hq : 0<q) :
    UniqueDiffWithinAt ℝ (T ∩ Iio q) q ∨
      ∃ r : ℝ, 0≤r ∧ r<q ∧ (r∈T ∨ (r=0 ∧ T ∩ Iio q=∅)) ∧
        (∀ z∈Ioo r q,z∉T) := by
  let L := T ∩ Iio q
  have hqL : q∉L := by simp [L]
  by_cases hCl : q ∈ closure L
  · left
    rw [uniqueDiffWithinAt_iff_accPt,accPt_principal_iff_nhdsWithin]
    change (𝓝[L \ {q}] q).NeBot
    rw [sdiff_singleton_eq_self hqL]
    exact mem_closure_iff_nhdsWithin_neBot.mp hCl
  · right
    by_cases hN : L.Nonempty
    · have hBall : ∃ ε : ℝ, 0<ε ∧ ∀ y∈L, ε≤dist q y := by
        by_contra! h
        apply hCl
        exact Metric.mem_closure_iff.mpr h
      obtain ⟨ε,hε,hAway⟩ := hBall
      have he : L = T∩Iic (q-ε) := by
        ext y
        constructor
        · intro hy
          have hh := hAway y hy
          have hz : y<q := hy.2
          rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hz)] at hh
          exact ⟨hy.1,show y≤q-ε from by linarith⟩
        · intro hy
          have hy1 : y≤q-ε := hy.2
          exact ⟨hy.1,show y<q from by linarith⟩
      have hLClosed : IsClosed L := he ▸ hClosed.inter isClosed_Iic
      have hb : BddAbove L := ⟨q,fun _ h=>h.2.le⟩
      let r := sSup L
      have hr := hLClosed.csSup_mem hN hb
      refine ⟨r,(hT hr.1).1,hr.2,Or.inl hr.1,?_⟩
      intro z hz hmem
      exact hz.1.not_ge (le_csSup hb (show z∈L from ⟨hmem,hz.2⟩))
    · have hEmpty : L=∅ := Set.not_nonempty_iff_eq_empty.mp hN
      refine ⟨0,le_rfl,hq,Or.inr ⟨rfl,hEmpty⟩,?_⟩
      intro z hz hmem
      have : z∈L := ⟨hmem,hz.2⟩
      simp [hEmpty] at this

theorem no_scalar_mass_in_final_gap {α : Measure ℝ} {T : Set ℝ}
    (hz : α Tᶜ=0) {r q : ℝ} (hg : ∀ z∈Ioo r q,z∉T) :
    α (Ioo r q)=0 :=
  measure_mono_null (fun z h=>hg z h) hz

theorem zero_mass_at_artificial_base {α : Measure ℝ} {T : Set ℝ}
    (hz : α Tᶜ=0) {q t : ℝ} (ht : t<q) (he : T∩Iio q=∅) :
    α (Icc 0 t)=0 := by
  apply measure_mono_null _ hz
  intro z hzT h
  have h1 : z∈T∩Iio q:=⟨h,hzT.2.trans_lt ht⟩
  simp [he] at h1

end SK.ScalarCascade
end
end
#print axioms SK.ScalarCascade.scalar_top_cases
#print axioms SK.ScalarCascade.no_scalar_mass_in_final_gap
#print axioms SK.ScalarCascade.zero_mass_at_artificial_base
