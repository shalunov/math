import Lipecki2013.Events
import PureDonor.PrintedPureBandFullHull1173
noncomputable section
open Set Filter MeasureTheory Function Topology InvariantsAndUniversality.MeasureGeometry
open scoped ENNReal NNReal
namespace Lipecki2013
set_option maxHeartbeats 340000
variable {Ω : Type*}

open Lipecki2015
variable {m n : MeasurableSpace Ω}
variable {μ : @Measure Ω m} [@IsFiniteMeasure Ω m μ] {U : Set Ω}

theorem shrink (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ] (T : Set Ω)
    (Q : RawOutputFinitePartition n) :
    ∀ᵐ x ∂μ.restrict T, rawFiniteHullCount (m := m) (μ.restrict T) Q x ≤
      rawFiniteHullCount (m := m) μ Q x := by
  classical
  have hx (j : Fin Q.width) :
      rawBaseHull (m := m) (μ.restrict T) (Q.cell j) ≤ᵐ[μ.restrict T]
        rawBaseHull (m := m) μ (Q.cell j) :=
    rawBaseHull_least_ae (m := m) (μ.restrict T)
      (@measurableSet_toMeasurable Ω m μ _) (@subset_toMeasurable Ω m μ _)
  filter_upwards [ae_all_iff.mpr hx] with x h
  unfold rawFiniteHullCount
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h j (Finset.mem_filter.mp hj).2⟩

variable {P : ℕ → RawOutputFinitePartition n}

abbrev patch (μ : @Measure Ω m) (P : ℕ → RawOutputFinitePartition n) :=
  rawRelativeInfiniteRank (m := m) μ P univ

theorem outside_bounded (cof : RawHullRankCofinal (m := m) μ P) :
    RawHullCountBoundedAE (m := m) (μ.restrict (patch μ P)ᶜ) n := by
  intro Q
  have h : RawMS m (patch μ P) := rawRelativeInfiniteRank_measurable (m := m) μ P univ
  have e : ∀ᵐ x ∂μ.restrict (patch μ P)ᶜ, ∀ i, ∃ j,
      rawFiniteHullCount (m := m) μ (Q i) x ≤ rawFiniteHullCount (m := m) μ (P j) x :=
    (Measure.absolutelyContinuous_restrict (μ := μ)).ae_le (ae_all_iff.mpr fun i => cof (Q i))
  have t := @ae_restrict_mem Ω m μ _ h.compl
  filter_upwards [t,e,ae_all_iff.mpr fun i => shrink μ (patch μ P)ᶜ (Q i)] with x hx f u
  have hB : BddAbove (range fun j => rawRelativeHullCount (m := m) μ univ (P j) x) :=
    not_not.mp fun v => hx ((rawRelativeInfiniteRank_spec (m := m) μ P univ x).mpr v)
  obtain ⟨b,hb⟩ := hB
  refine ⟨b,?_⟩
  rintro z ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := f i
  apply ((u i).trans hj).trans
  rw [← rawRelativeHullCount_univ (m := m) μ (P j) x]
  exact hb (mem_range_self j)

theorem outside_ca (cof : RawHullRankCofinal (m := m) μ P)
    (x : Extensions (μ.restrict (patch μ P)ᶜ) n) : IsCA x := by
  obtain ⟨_,_,ca,_⟩ := rawSigmaJoin_of_finite_hull_rank (m := m)
    (μ.restrict (patch μ P)ᶜ) (outside_bounded cof)
  exact ca x.raw fun _ h => value_base x h

def clip (h : RawMS m U) (x : Extensions μ n) : Extensions (μ.restrict U) n :=
  ⟨slice x.raw (liftEvent n h),by
    intro B
    have e := value_base x (@MeasurableSet.inter Ω m _ _ B.2 h)
    exact e.trans (@Measure.restrict_apply Ω m μ U B.1 B.2).symm⟩

theorem upper (cof : RawHullRankCofinal (m := m) μ P) (x : Extensions μ n) :
    mass (part x.raw) ≤ μ (patch μ P) := by
  have h : RawMS m (patch μ P) := rawRelativeInfiniteRank_measurable (m := m) μ P univ
  exact (pure_mass_le x.raw (liftEvent n h) (outside_ca cof (clip h.compl x))).trans_eq
    (value_base x h)

end Lipecki2013
