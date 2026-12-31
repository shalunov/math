import Lipecki2013.Mass
import Mathlib.SetTheory.Cardinal.Continuum
noncomputable section
open Set Filter MeasureTheory Function Topology InvariantsAndUniversality.MeasureGeometry
open scoped ENNReal NNReal
namespace Lipecki2013
set_option maxHeartbeats 340000
variable {Ω : Type*}

open Lipecki2015
variable {m n : MeasurableSpace Ω}
variable {μ : @Measure Ω m} [@IsFiniteMeasure Ω m μ] {U : Set Ω}

open scoped Cardinal
open Cardinal

abbrev NonCAExtreme (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ] (n : MeasurableSpace Ω) :=
  {x : Extensions μ n // Extreme x ∧ ¬ IsCA x}

abbrev ExtremeFamily (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ] (n : MeasurableSpace Ω) :=
  {x : Extensions μ n // Extreme x}

theorem card_tag : #Tag = 2 ^ 𝔠 := by
  simp only [Tag,RawPureCubeColumn,Cardinal.mk_arrow,Cardinal.mk_bool,Cardinal.mk_nat,
    Cardinal.lift_id,Cardinal.two_power_aleph0]

theorem tag_bound {Z : Type*} (f : Tag → Z) (h : Injective f) :
    2 ^ 𝔠 ≤ #Z := by
  have t := Cardinal.lift_mk_le_lift_mk_of_injective h
  simpa only [card_tag,Cardinal.lift_power,Cardinal.lift_continuum,Cardinal.lift_two,
    Cardinal.lift_id',Cardinal.lift_id] using t

theorem many_nonCA (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ] (n : MeasurableSpace Ω)
    (fail : ¬ ∀ x : Extensions μ n, IsCA x) :
    2 ^ 𝔠 ≤ #(NonCAExtreme μ n) := by
  obtain ⟨P,cof,_⟩ := exists_rawHullInfinitePatch_full_sequence (m := m) (n := n) μ
  obtain ⟨x,e,_⟩ := pairwise_extremes cof (pos_iff_ne_zero.mpr (mt (allCA_iff_null cof).mpr fail))
  refine tag_bound (fun s => (⟨x s,(e s).1,(e s).2.1⟩ : NonCAExtreme μ n)) ?_
  exact fun _ _ eq => x.injective (congrArg Subtype.val eq)

theorem iii_to_i (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ] (n : MeasurableSpace Ω)
    (small : #(NonCAExtreme μ n) < 2 ^ 𝔠) : ∀ x : Extensions μ n, IsCA x :=
  by_contra fun fail => small.not_ge (many_nonCA μ n fail)

theorem ii_to_i (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ] (n : MeasurableSpace Ω)
    (small : #(ExtremeFamily μ n) ≤ 𝔠) : ∀ x : Extensions μ n, IsCA x := by
  have le : #(NonCAExtreme μ n) ≤ #(ExtremeFamily μ n) := by
    apply Cardinal.mk_le_of_injective (f := fun x : NonCAExtreme μ n => (⟨x.val,x.property.1⟩ : ExtremeFamily μ n))
    exact fun _ _ h => Subtype.ext (congrArg (fun z : ExtremeFamily μ n => z.val) h)
  exact iii_to_i μ n ((le.trans small).trans_lt (Cardinal.cantor _))

end Lipecki2013
