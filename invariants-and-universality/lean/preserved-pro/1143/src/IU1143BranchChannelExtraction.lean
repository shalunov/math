module

public import IU1143ChannelCoupling
public import SecondMarginal
public import GeneratingObservations

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.StatisticalExperiments

section RankTwo
variable {S B I : Type*} [MeasurableSpace S] [MeasurableSpace B]

/-- An actual disjoint pair of full fixed-marginal rows witnesses
rank two on every positive measurable cut. This supplies the exact
rank-two conull premise of the published second-marginal theorem. -/
theorem singularFullRows_rank_two_conull
    (P : I → Measure S) {p : S → B} (hp : Measurable p) (m : Measure B)
    (hm : ∀ i, (P i).map p = m)
    (hBranch : SingularRowsOnCuts (measurablePullbackBase hp) P)
    {R : Set B}
    (hR : ObservationRankLevel P p m {C | MeasurableSet C} 2 R) :
    m Rᶜ = 0 := by
  classical
  by_contra hn
  obtain ⟨i,j,hij⟩ := hBranch univ (@MeasurableSet.univ S (measurablePullbackBase hp).sigma)
  have hsing : P i ⟂ₘ P j := by simpa only [Measure.restrict_univ] using hij
  obtain ⟨D,hD,hi,hj⟩ := hsing
  let C : Fin 2 → Set S := fun k => if k = 0 then Dᶜ else D
  let W : Fin 2 → I := fun k => if k = 0 then i else j
  have hCm : ∀ k, MeasurableSet (C k) := by
    intro k
    by_cases hk : k = 0
    · unfold C
      rw [ite_eq_left hk]
      exact hD.compl
    · unfold C
      rw [ite_eq_right hk]
      exact hD
  have hCdis : Pairwise (Function.onFun Disjoint C) := by
    intro a b hab
    change Disjoint (C a) (C b)
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun e => hab (ha.trans e.symm)
      unfold C
      rw [ite_eq_left ha, ite_eq_right hb]
      exact disjoint_compl_left
    · have hb : b = 0 := by omega
      unfold C
      rw [ite_eq_right ha, ite_eq_left hb]
      exact disjoint_compl_right
  have hCnull (k : Fin 2) : P (W k) (C k)ᶜ = 0 := by
    by_cases hk : k = 0
    · unfold W C
      rw [ite_eq_left hk, ite_eq_left hk, compl_compl]
      exact hi
    · unfold W C
      rw [ite_eq_right hk, ite_eq_right hk]
      exact hj
  have hObs : RankObservedOn P p m {C | MeasurableSet C} Rᶜ 2 := by
    refine ⟨Rᶜ,Subset.rfl,hR.1.compl,bot_lt_iff_ne_bot.mpr hn,C,hCm,hCdis,?_⟩
    intro k
    let ρ := (P (W k)).restrict (p ⁻¹' Rᶜ)
    have hρ : ρ.map p = m.restrict Rᶜ := by
      change ((P (W k)).restrict (p ⁻¹' Rᶜ)).map p = _
      rw [← Measure.restrict_map hp hR.1.compl,hm]
    refine ⟨ρ,⟨(CountablyGeneratedAC.generator P (W k)).mono Measure.restrict_le_self,hρ⟩,?_⟩
    rw [show ρ = (P (W k)).restrict (p ⁻¹' Rᶜ) from rfl,
      Measure.restrict_apply (hCm k).compl]
    exact measure_mono_null inter_subset_left (hCnull k)
  have hh := (hR.2 Rᶜ hR.1.compl).mpr hObs
  rw [compl_inter_self,measure_empty] at hh
  exact (lt_irrefl _ hh)

#print axioms singularFullRows_rank_two_conull
end RankTwo

noncomputable section Channel
open TopologicalSpace
set_option maxHeartbeats 800000
variable {S W X Y K J : Type*}
variable [MeasurableSpace S] [MeasurableSpace W]
variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
local instance (priority := 10000) extractedPairMS : MeasurableSpace (X × Y) := borel _
local instance (priority := 10000) extractedPairBorel : BorelSpace (X × Y) := ⟨rfl⟩

/-- The section extracted from the original unmarked embedding is used
on the whole source band, with one channel and one actual compact Radon law. -/
theorem branchingUnmarkedPhysical_extract_actualCoupling [Nonempty K]
    (G : K → Measure S) (T : K → Measure W) (H : J → Measure W)
    [∀ k, IsFiniteMeasure (G k)] [∀ k, IsFiniteMeasure (T k)]
    {p : S → X} {q : W → Y} (hp : Measurable p) (hq : Measurable q)
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (ν : Measure Y) [IsFiniteMeasure ν] [ν.Regular]
    (hG : ∀ k, (G k).map p = μ) (hT : ∀ k, (T k).map q = ν)
    (hMass : μ univ = ν univ) (hFull : GeneratedCompleteLiftFamily G p μ)
    (hBranch : SingularRowsOnCuts (measurablePullbackBase hp) G)
    (hIso : ∀ a b, overlapDistance (T a) (T b) = overlapDistance (G a) (G b))
    (hHost : ∀ k, CountablyGeneratedAC H (T k))
    (hX : IsTopologicalBasis {C : Set X | IsClopen C})
    (hY : IsTopologicalBasis {C : Set Y | IsClopen C}) :
    ∃ (F : PositiveBandArrow G H)
      (L : PositiveBandArrow (fun _ : K => μ) (fun _ : K => ν))
      (α : Measure (X × Y)), IsFiniteMeasure α ∧ α.Regular ∧
      α.map Prod.fst = μ ∧ α.map Prod.snd = ν ∧ PreservesPhysicalSingularity F ∧
      (∀ (u : Measure S) [IsFiniteMeasure u], CountablyGeneratedAC G u →
        (F.map u).map q = L.map (u.map p)) ∧
      L.map μ = ν ∧
      ∀ U V, IsClopen U → IsClopen V → α (U ×ˢ V) = channelRestriction μ ν L U V := by
  classical
  choose R hRank using observationRankLevel_exists G hp μ hG hFull
    (A := {C | MeasurableSet C}) (fun _ h => h)
  have h₂ := singularFullRows_rank_two_conull G hp μ hG hBranch (hRank 2)
  have hEqual (k : K) : T k univ = G k univ := by
    calc
      T k univ = (T k).map q univ := by rw [Measure.map_apply hq MeasurableSet.univ, preimage_univ]
      _ = (G k).map p univ := by rw [hT, hG, hMass]
      _ = G k univ := by rw [Measure.map_apply hp MeasurableSet.univ, preimage_univ]
  obtain ⟨_, L, _, hone, _, _, _, ⟨J₀, hj, hd, hspan, I, hI, _, _⟩, hEvery⟩ :=
    secondMarginalChannel hp hq hG hT hFull hRank h₂ hEqual hIso
  let F : PositiveBandArrow G H :=
    ⟨I, hI.finite, fun u _ hu => (hI.image u hu).of_generators hHost, hI.add, hI.smul⟩
  have hF : PreservesPhysicalSingularity F := by
    intro u v _ _ hu hv hsing
    have hz : u ⊓ v = 0 := (Measure.mutuallySingular_iff_disjoint.mp hsing).eq_bot
    let : IsFiniteMeasure (u ⊓ v) := isFiniteMeasure_of_le u inf_le_left
    apply Measure.mutuallySingular_iff_disjoint.mpr
    apply disjoint_iff.mpr
    change I u ⊓ I v = 0
    exact (hI.inf u v hu hv).symm.trans ((finiteDecoder_congr (D := I) _ _ hz).trans F.zero)
  have hL : ∀ (u : Measure S) [IsFiniteMeasure u], CountablyGeneratedAC G u →
      (F.map u).map q = L.map (u.map p) :=
    hEvery J₀ (fun r hr => (hj r hr).1) hd hspan I hI
  have hCutMass (A : Set X) (hA : IsClopen A) : channelRestriction μ ν L A univ = μ A := by
    let k : K := Classical.choice inferInstance
    let u := (G k).restrict (p ⁻¹' A)
    have hu : CountablyGeneratedAC G u :=
      (CountablyGeneratedAC.generator G k).mono Measure.restrict_le_self
    have he : u.map p = μ.restrict A := by
      unfold u
      rw [← Measure.restrict_map hp hA.isOpen.measurableSet, hG k]
    have e : (F.map u).map q = channelRestriction μ ν L A :=
      (hL u hu).trans (finiteDecoder_congr (D := L.map) _ _ he)
    calc
      channelRestriction μ ν L A univ = (F.map u).map q univ := by rw [e]
      _ = F.map u univ := by rw [Measure.map_apply hq MeasurableSet.univ, preimage_univ]
      _ = u univ := hI.mass u hu
      _ = u.map p univ := by rw [Measure.map_apply hp MeasurableSet.univ, preimage_univ]
      _ = μ A := by rw [he, Measure.restrict_apply_univ]
  obtain ⟨α, hfin, hreg, hx, hy, hα⟩ :=
    channel_has_actual_Radon_coupling_checked_finite_tests1143 μ ν L hone hCutMass hX hY
  exact ⟨F, L, α, hfin, hreg, hx, hy, hF, hL, hone, hα⟩

#print axioms branchingUnmarkedPhysical_extract_actualCoupling
end Channel
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
