module
public import Blocks
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

theorem punctured_preconnected {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball (0 : ℂ) r ∩ {0}ᶜ) := by
  have h : Convex ℝ {z : ℂ | z.re < Real.log r} :=
    convex_halfSpace_lt (.mk Complex.add_re Complex.smul_re) _
  have he : Complex.exp '' {z : ℂ | z.re < Real.log r} = ball (0:ℂ) r ∩ {0}ᶜ := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨mem_ball_zero_iff.mpr (by rw [Complex.norm_exp]; exact (Real.lt_log_iff_exp_lt hr).mp hw),Complex.exp_ne_zero w⟩
    · rintro ⟨hz,hn⟩
      refine ⟨Complex.log z,?_,Complex.exp_log hn⟩
      exact (Complex.log_re z).trans_lt
        (Real.log_lt_log (norm_pos_iff.mpr hn) (mem_ball_zero_iff.mp hz))
  rw [← he]
  exact h.isPreconnected.image _ Complex.continuous_exp.continuousOn

variable {X : Type} [TopologicalSpace X]

/-- Only the punctured neighborhood action of the local uniformizers
is needed. No maximum principle or continuation property is a field. -/
structure Parameters (X : Type) [TopologicalSpace X] where
  u : X → ℂ → X
  center : ∀ x, u x 0 = x
  localMap : ∀ x, ∀ᶠ z in 𝓝 (0 : ℂ), map (u x) (𝓝[≠] z) = 𝓝[≠] (u x z)

theorem Parameters.at_zero (P : Parameters X) (x : X) :
    map (P.u x) (𝓝[≠] (0 : ℂ)) = 𝓝[≠] x := by
  simpa only [P.center] using (P.localMap x).self_of_nhds

theorem fill_hole {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hz : ∀ᶠ w in 𝓝[≠] z, f w = 0) : f =ᶠ[𝓝 z] fun _ => 0 := by
  have h := tendsto_nhds_unique
    (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
    ((tendsto_const_nhds (x := (0:ℂ))).congr' (EventuallyEq.symm hz))
  filter_upwards [eventually_nhdsWithin_iff.mp hz] with w hw
  by_cases he : w = z
  · exact he.symm ▸ h
  · exact hw he

theorem Parameters.extend [T1Space X] [PreconnectedSpace X] (P : Parameters X) (F : X → ℂ)
    (ha : ∀ x, ∀ᶠ z in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ (F ∘ P.u x) z)
    (a b : X) (hz : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F (P.u a z) = 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), F (P.u b z) = 0 := by
  let U := {x | ∀ᶠ y in 𝓝[≠] x, F y = 0}
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have h : ∀ᶠ y in 𝓝 x, y ∈ ({x} : Set X)ᶜ → F y = 0 := (eventually_nhdsWithin_iff (s := {x}ᶜ)).mp hx
    change ∀ᶠ y in 𝓝 x, y ∈ U
    filter_upwards [eventually_eventually_nhds.mpr h] with y hy
    by_cases e : y = x
    · exact e.symm ▸ hx
    · exact ((isOpen_compl_singleton.eventually_mem e).mp hy).filter_mono nhdsWithin_le_nhds
  have hc : IsClosed U := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨r,hr,h⟩ := Metric.mem_nhdsWithin_iff.mp ((ha x).and
      ((P.localMap x).filter_mono nhdsWithin_le_nhds))
    have hh : AnalyticOnNhd ℂ (F ∘ P.u x) (ball 0 r ∩ {0}ᶜ) := fun z hz => (h hz).1
    have hne : ∀ᶠ y in 𝓝[≠] x, y ∉ U := by
      rw [← P.at_zero x,eventually_map]
      filter_upwards [(Metric.mem_nhdsWithin_iff.mpr
        ⟨r,hr,Subset.rfl⟩ : ball (0:ℂ) r ∩ {0}ᶜ ∈ 𝓝[≠] (0:ℂ))] with z hz'
      intro hz0
      change ∀ᶠ y in 𝓝[≠] P.u x z, F y = 0 at hz0
      rw [← (h hz').2,eventually_map] at hz0
      have eq := hh.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (punctured_preconnected hr) hz' (fill_hole (hh z hz') hz0)
      apply hx
      change ∀ᶠ y in 𝓝[≠] x, F y = 0
      rw [← P.at_zero x,eventually_map]
      exact Metric.mem_nhdsWithin_iff.mpr ⟨r,hr,fun z hz => eq hz⟩
    change ∀ᶠ y in 𝓝 x, y ∉ U
    filter_upwards [eventually_nhdsWithin_iff.mp hne] with y hy
    by_cases e : y = x
    · exact e.symm ▸ hx
    · exact hy e
  have hmem : a ∈ U := by
    change ∀ᶠ y in 𝓝[≠] a, F y = 0
    rwa [← P.at_zero a,eventually_map]
  have hb : b ∈ U := by
    rcases isClopen_iff.mp ⟨hc,hu⟩ with he|he
    · rw [he] at hmem
      contradiction
    · rw [he]; exact mem_univ b
  change ∀ᶠ y in 𝓝[≠] b, F y = 0 at hb
  rwa [← P.at_zero b,eventually_map] at hb
end EAC.ResultI
end
