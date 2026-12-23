module
public import OmittedMetricWeightExact
public import OmittedGroupSimultaneousExact

@[expose] public section
universe u

namespace InvariantsUniversality.OmittedGroup.Metric
open IU.FixedGroupHosts
open Topology TopologicalSpace
open scoped Cardinal

noncomputable abbrev SingularContinuumGuestWeight : Cardinal.{u} :=
  Order.succ (Cardinal.continuum : Cardinal.{u}).ord.cof

/-- A single discrete guest, of the exact critical weight, is omitted
by every metrizable host in any one list of length at most the continuum. -/
theorem singular_continuum_discrete_omission {I : Type u}
    (hsg : (Cardinal.continuum : Cardinal.{u}).IsSingular)
    (hI : #I ≤ (Cardinal.continuum : Cardinal.{u}))
    (A : I → Type u) [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, MetrizableSpace (A i)]
    (hW : ∀ i, WeightAtMost (A i) (Cardinal.continuum : Cardinal.{u})) :
    ∃ (S : Type u) (gS : Group S) (topS : TopologicalSpace S),
      letI := gS
      letI := topS
      DiscreteTopology S ∧ MetrizableSpace S ∧ IsTopologicalGroup S ∧
        WeightExactly S SingularContinuumGuestWeight.{u} ∧
        (∀ i, ¬ ∃ f : S →* A i, Function.Injective f) := by
  obtain ⟨S, gS, hS, homit⟩ := locally_finite_group_omitted_by_small_list
    le_rfl Cardinal.two_power_aleph0.symm hsg Nat.prime_two A hI
    (fun i => metrizable_card_of_weight_le_continuum (hW i))
  let _ := gS
  let _ : TopologicalSpace S := ⊥
  let _ : DiscreteTopology S := discreteTopology_bot S
  have hWt := discrete_weight_is_cardinal S
  rw [hS.card] at hWt
  exact ⟨S, gS, ⊥, inferInstance, inferInstance, inferInstance, hWt, homit⟩

def UniversalMetrizableGroupAt (H : Type u) [Group H] [TopologicalSpace H]
    (tau : Cardinal.{u}) : Prop :=
  ∀ (S : Type u) [Group S] [TopologicalSpace S] [MetrizableSpace S] [IsTopologicalGroup S],
    WeightAtMost S tau → ∃ f : S →* H, Topology.IsEmbedding f

/-- The nonuniversality assertion over the full closed weight interval
in 16.4.9; the previous theorem gives the simultaneous exact small witness. -/
theorem singular_continuum_not_universal_metrizable
    (hsg : (Cardinal.continuum : Cardinal.{u}).IsSingular) {tau : Cardinal.{u}}
    (hlo : SingularContinuumGuestWeight.{u} ≤ tau) (hhi : tau ≤ Cardinal.continuum)
    (H : Type u) [Group H] [TopologicalSpace H] [MetrizableSpace H] [IsTopologicalGroup H]
    (hW : WeightExactly H tau) : ¬ UniversalMetrizableGroupAt H tau := by
  intro hall
  have hu : #(ULift.{u} Unit) ≤ (Cardinal.continuum : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_unit, Cardinal.lift_one]
    exact Cardinal.one_le_aleph0.trans hsg.aleph0_le
  have hWK : WeightAtMost H (Cardinal.continuum : Cardinal.{u}) := by
    obtain ⟨b, hb, hcard⟩ := hW.1
    exact ⟨b, hb, hcard.trans hhi⟩
  obtain ⟨S, gS, topS, _hDisc, hMet, hGroup, hWeight, hNo⟩ :=
    singular_continuum_discrete_omission hsg hu (fun _ : ULift.{u} Unit => H) (fun _ => hWK)
  let _ := gS
  let _ := topS
  let _ := hMet
  let _ := hGroup
  have hS : WeightAtMost S tau := by
    obtain ⟨b, hb, hcard⟩ := hWeight.1
    exact ⟨b, hb, hcard.trans hlo⟩
  obtain ⟨f, hf⟩ := hall S hS
  exact hNo (ULift.up ()) ⟨f, hf.injective⟩

end InvariantsUniversality.OmittedGroup.Metric

#print axioms InvariantsUniversality.OmittedGroup.Metric.singular_continuum_discrete_omission
#print axioms InvariantsUniversality.OmittedGroup.Metric.singular_continuum_not_universal_metrizable
