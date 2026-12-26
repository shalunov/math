import FixedCardinal
import GroundPart
import OmittedMetrizableGroupsExact
import SinPart

/-!
Native group statements for §16.4.10, lines 3779–3784.
Each implication is interpreted in a single universe. In particular, the
positive and negative implications use separate cardinal hypotheses.
-/

set_option autoImplicit false
set_option warningAsError true

universe u

namespace InvariantsUniversality.OmittedGroup

open scoped Cardinal
open Topology TopologicalSpace

/-- The same discrete guest works for the entire family. The profile is the
original one from §16.4.7, including local finiteness and the prime-dependent
exponent and derived group bounds. -/
theorem fixedK_discrete_omission (hc : Cardinal.continuum.{u} = fixedK)
    {p : ℕ} (hp : Nat.Prime p) {I : Type u} (A : I → Type u) [∀ i, Group (A i)]
    (hI : #I ≤ fixedK) (hA : ∀ i, #(A i) ≤ fixedK) :
    ∃ (S : Type u) (g : Group S) (t : TopologicalSpace S),
      letI := g
      letI := t
      GroupShape (S := S) (ℵ_ 2) p ∧ DiscreteTopology S ∧ MetrizableSpace S ∧
      IsTopologicalGroup S ∧ Metric.SmallInvariantNeighborhoods S ∧
      IU.FixedGroupHosts.WeightExactly S (ℵ_ 2) ∧
      (∀ i, ¬∃ f : S →* A i, Function.Injective f) := by
  have hsize : Order.succ (fixedK.{u}).ord.cof = ℵ_ 2 := by
    rw [fixedK_cof, Cardinal.succ_aleph, one_add_one_eq_two]
  obtain ⟨S, g, hS, hno⟩ := locally_finite_group_omitted_by_small_list
    le_rfl (hc.symm.trans Cardinal.two_power_aleph0.symm) fixedK_singular hp A hI hA
  let : Group S := g
  let : TopologicalSpace S := ⊥
  let : DiscreteTopology S := discreteTopology_bot S
  rw [hsize] at hS
  have hweight := Metric.discrete_weight_is_cardinal S
  rw [hS.card] at hweight
  exact ⟨S, g, ⊥, hS, inferInstance, inferInstance, inferInstance,
    Metric.discrete_smallInvariantNeighborhoods S, hweight, hno⟩

/-- In the continuum case, even one abstract host fails. The second
conjunct tests only metrizable SIN guests against a metrizable SIN host. -/
theorem fixedK_negative (hc : Cardinal.continuum.{u} = fixedK) :
    ¬ ExistsUniversalAbstract fixedK.{u} ∧ ¬ Metric.ExistsUniversalMetrizableSIN fixedK.{u} := by
  refine ⟨?_, Metric.not_existsUniversalMetrizableSIN hc fixedK_singular⟩
  rintro ⟨H, gH, hH, hu⟩
  let : Group H := gH
  have hI : #(ULift.{u} Unit) ≤ fixedK.{u} := by
    rw [Cardinal.mk_uLift, Cardinal.mk_unit, Cardinal.lift_one]
    exact Cardinal.one_le_aleph0.trans fixedK_singular.aleph0_le
  obtain ⟨S, gS, _, hS, _, _, _, _, _, hno⟩ := fixedK_discrete_omission hc
    Nat.prime_two (fun _ : ULift.{u} Unit => H) hI (fun _ => hH.le)
  let : Group S := gS
  exact hno (ULift.up ()) (hu S (hS.card.le.trans alephTwo_lt_fixedK.le))

/-- Apply the original metric host construction to discrete guests under GCH. -/
theorem fixedK_abstract_positive (h : GCH.{u}) : ExistsUniversalAbstract fixedK.{u} :=
  existsUniversalAbstract_of_power (Cardinal.aleph0_lt_aleph_one.trans alephOne_lt_fixedK)
    (fixedK_power h) (fixedK_sequence h)

end InvariantsUniversality.OmittedGroup

#print axioms InvariantsUniversality.OmittedGroup.fixedK_discrete_omission
#print axioms InvariantsUniversality.OmittedGroup.fixedK_negative
#print axioms InvariantsUniversality.OmittedGroup.fixedK_abstract_positive
