module
public import MaximumPole
public import Contact
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

variable {X : Type} [TopologicalSpace X] (P : Parameters X)

/-- Fill the deleted values of a function without poles. The replacements
agree in overlapping charts by uniqueness of the punctured limit. -/
theorem Parameters.fill (F : X → ℂ) (h : ∀ x, SamePart (F ∘ P.u x) 0) :
    ∃ G : X → ℂ, Continuous G ∧ ∀ x, AnalyticAt ℂ (G ∘ P.u x) 0 ∧
      F =ᶠ[𝓝[≠] x] G := by
  have ht (x : X) : ∃ u, AnalyticAt ℂ u 0 ∧ F ∘ P.u x =ᶠ[𝓝[≠] (0:ℂ)] u := by
    simpa only [SamePart,sub_zero] using h x
  choose g hg he using ht
  let G (x : X) := g x 0
  have htend (x : X) : Tendsto F (𝓝[≠] x) (𝓝 (G x)) := by
    rw [← P.at_zero x,tendsto_map'_iff]
    exact ((hg x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (he x).symm
  have key (x : X) : (G ∘ P.u x) =ᶠ[𝓝 (0:ℂ)] g x := by
    filter_upwards [P.localMap x,(hg x).eventually_analyticAt,
      eventually_nhdsWithin_iff.mp (eventually_eventually_nhdsWithin.mpr (he x))]
      with z hz ha he'
    by_cases h0 : z = 0
    · subst z; rw [Function.comp_apply,P.center]
    have hf := htend (P.u x z)
    rw [← hz,tendsto_map'_iff] at hf
    have ht := he' h0
    rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds h0)] at ht
    exact tendsto_nhds_unique hf ((ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      ((EventuallyEq.symm ht).filter_mono nhdsWithin_le_nhds))
  have he' (x : X) : F =ᶠ[𝓝[≠] x] G := by
    rw [← P.at_zero x]
    exact eventually_map.mpr ((he x).trans ((key x).symm.filter_mono nhdsWithin_le_nhds))
  refine ⟨G,continuous_iff_continuousAt.mpr ?_,fun x => ⟨(hg x).congr (key x).symm,he' x⟩⟩
  intro x
  exact continuousAt_iff_punctured_nhds.mpr ((htend x).congr' (he' x))

/-- On compact connected parameters every germwise nonconstant function
has a place where its principal part is nonzero. -/
theorem Parameters.pole [CompactSpace X] [PreconnectedSpace X] [T1Space X] (F : X → ℂ)
    (h : ∀ c : ℂ, ¬ ∀ x, ∀ᶠ y in 𝓝[≠] x, F y = c) :
    ∃ x, ¬ SamePart (F ∘ P.u x) 0 := by
  by_contra! he
  obtain ⟨G,hc,ha⟩ := P.fill F he
  have hn : (univ : Set X).Nonempty := by
    by_contra hn
    exact h 0 fun x => (hn ⟨x,mem_univ _⟩).elim
  obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMaxOn hn hc.norm.continuousOn
  have mx : IsLocalMax (norm ∘ (G ∘ P.u x)) (0:ℂ) := by
    apply Eventually.of_forall
    intro z
    simp only [Function.comp_apply,P.center]
    exact hm (mem_univ (P.u x z))
  have eq := Complex.eventually_eq_of_isLocalMax_norm
    ((ha x).1.eventually_analyticAt.mono fun _ ha => ha.differentiableAt) mx
  simp only [Function.comp_apply,P.center] at eq
  let H (y : X) := G y - G x
  have reg (b : X) : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ (H ∘ P.u b) z :=
    (((ha b).1.sub analyticAt_const).eventually_analyticAt).filter_mono nhdsWithin_le_nhds
  have start : ∀ᶠ z in 𝓝[≠] (0:ℂ), H (P.u x z) = 0 :=
    (eq.filter_mono nhdsWithin_le_nhds).mono fun _ hz => sub_eq_zero.mpr hz
  apply h (G x)
  intro y
  have hy : ∀ᶠ t in 𝓝[≠] y, H t = 0 := by
    rw [← P.at_zero y,eventually_map]
    exact P.extend H reg x y start
  exact ((ha y).2.and hy).mono (fun _ hh => hh.1.trans (sub_eq_zero.mp hh.2))
end EAC.ResultI
end
