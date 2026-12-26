import RCStatement
import RCImage
open Set Function Filter MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.GregoryFragment (ValueList EnumerationTest)
open InvariantsUniversality.HomogeneousHost
open EastonGround
noncomputable section
namespace InvariantsUniversality.RandomCollapse10B1
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureGeometry.EventMeasureAlgebra

section Transport
variable {μ : Measure Cantor} [IsProbabilityMeasure μ] {z : TapeName}
  (E : EventMeasureAlgebra μ ≃o ↥(generated z))

def embed (u : EventMeasureAlgebra μ) : RO := (E u).val

omit [IsProbabilityMeasure μ] in
theorem embed_le (u v : EventMeasureAlgebra μ) : embed E u ≤ embed E v ↔ u ≤ v :=
  E.le_iff_le

omit [IsProbabilityMeasure μ] in
theorem embed_onto {b : RO} (hb : b ∈ generated z) : ∃ u, embed E u = b :=
  ⟨E.symm ⟨b,hb⟩,congrArg Subtype.val (E.apply_symm_apply ⟨b,hb⟩)⟩

theorem embed_bot : embed E ⊥ = ⊥ := by
  obtain ⟨u,hu⟩ := embed_onto E (generated_closed z).bottom
  exact le_bot_iff.mp (((embed_le E _ u).mpr bot_le).trans hu.le)

theorem embed_meet (u v : EventMeasureAlgebra μ) : embed E (u ⊓ v) = embed E u ⊓ embed E v := by
  refine le_antisymm (le_inf ((embed_le E _ _).mpr inf_le_left)
    ((embed_le E _ _).mpr inf_le_right)) ?_
  obtain ⟨a,ha⟩ := embed_onto E ((generated_closed z).meet (E u).property (E v).property)
  change embed E a = embed E u ⊓ embed E v at ha
  rw [← ha,embed_le]
  exact le_inf ((embed_le E _ _).mp (ha.le.trans inf_le_left))
    ((embed_le E _ _).mp (ha.le.trans inf_le_right))

theorem embed_compl (u : EventMeasureAlgebra μ) : embed E uᶜ = (embed E u)ᶜ := by
  have test (v : EventMeasureAlgebra μ) : embed E v ≤ (embed E u)ᶜ ↔ v ≤ uᶜ := by
    rw [le_compl_iff_disjoint_right,disjoint_iff,← embed_meet,← embed_bot E,
      show embed E (v ⊓ u) = embed E ⊥ ↔ v ⊓ u = ⊥ from
        ⟨fun h => E.injective (Subtype.ext h),congrArg (embed E)⟩,
      ← disjoint_iff,← le_compl_iff_disjoint_right]
  refine le_antisymm ((test _).mpr le_rfl) ?_
  obtain ⟨v,hv⟩ := embed_onto E ((generated_closed z).1 _ (E u).property)
  change embed E v = (embed E u)ᶜ at hv
  exact hv.ge.trans ((embed_le E _ _).mpr ((test _).mp hv.le))

theorem embed_inf (U : ℕ → EventMeasureAlgebra μ) :
    embed E (⨅ i, U i) = ⨅ i, embed E (U i) := by
  refine le_antisymm (le_iInf fun i => (embed_le E _ _).mpr (iInf_le U i)) ?_
  obtain ⟨v,hv⟩ := embed_onto E ((generated_closed z).inf (fun i => (E (U i)).property))
  change embed E v = ⨅ i, embed E (U i) at hv
  rw [← hv,embed_le]
  exact le_iInf fun i => (embed_le E _ _).mp (hv.le.trans (iInf_le _ i))

theorem event_inf {A : ℕ → Set Cantor} (m : ∀ n, MeasurableSet (A n)) :
    ofSet μ (MeasurableSet.iInter m) = ⨅ i, ofSet μ (m i) := by
  refine le_antisymm (le_iInf fun i => Measure.restrict_mono_set _ (iInter_subset A i)) ?_
  let u := ⨅ i, ofSet μ (m i)
  have e (i : ℕ) : μ.restrict (rep u) ≤ μ.restrict (A i) := by
    rw [← rep_restrict u]
    exact (show u ≤ ofSet μ (m i) from iInf_le _ i)
  change u.val ≤ μ.restrict (⋂ i, A i)
  rw [rep_restrict u]
  apply Measure.restrict_mono_ae
  filter_upwards [ae_all_iff.mpr fun i => (restrict_le_iff_event_aeLE μ (rep_measurable u) (m i)).mp
    (e i)] with x hx h
  exact mem_iInter.mpr fun i => hx i h

/-- Take representatives only for countably many bits. All Borel events
then pull back correctly by the complete algebra laws. -/
theorem realize : ∃ (F : Cantor → Cantor) (mf : Measurable F),
    ∀ A (m : MeasurableSet A), embed E (ofSet μ (m.preimage mf)) = ev z A := by
  let D (i : ℕ) := rep (E.symm ⟨z i,gen_bit z i⟩)
  have mD (i : ℕ) : MeasurableSet (D i) := rep_measurable _
  let F : Cantor → Cantor := fun r i => decide (r ∈ D i)
  have b (i : ℕ) : F ⁻¹' bit i = D i := by ext; simp [F,bit]
  have mf : Measurable F := measurable_pi_iff.mpr fun i => measurable_to_bool
    (show MeasurableSet (F ⁻¹' bit i) from (b i).symm ▸ mD i)
  refine ⟨F,mf,?_⟩
  intro A m
  revert m
  refine fun m => borel_induction
    (P := fun A => ∀ h : MeasurableSet A, embed E (ofSet μ (h.preimage mf)) = ev z A)
    ?_ ?_ ?_ m m
  · intro i _
    rw [ev_bit]
    have e : ofSet μ ((bit_meas i).preimage mf) = E.symm ⟨z i,gen_bit z i⟩ :=
      Subtype.ext ((congrArg (fun C => μ.restrict C) (b i)).trans (rep_restrict _).symm)
    rw [e]
    exact congrArg Subtype.val (E.apply_symm_apply ⟨z i,gen_bit z i⟩)
  · intro C mc hc _
    rw [ev_compl z mc,← hc mc,← embed_compl]
    exact congrArg (embed E) (notEvent_ofSet μ (mc.preimage mf)).symm
  · intro C mc hc _
    have e : ofSet μ ((MeasurableSet.iInter mc).preimage mf) =
        ofSet μ (MeasurableSet.iInter (fun i => (mc i).preimage mf)) :=
      Subtype.ext (congrArg (fun B => μ.restrict B) (preimage_iInter : F ⁻¹' (⋂ i, C i) =
        ⋂ i, F ⁻¹' C i))
    rw [e,event_inf (fun i => (mc i).preimage mf),embed_inf,ev_iInter z mc]
    exact iInf_congr fun i => hc i (mc i)

include E in
theorem pull_law (ha : Atomless (generated z)) :
    ∃ ν : Measure Cantor, IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧ randomBoolean ν z = ⊤ := by
  obtain ⟨F,mf,h⟩ := realize E
  have test (A : Set Cantor) (m : MeasurableSet A) : μ.map F A = 0 ↔ ev z A = ⊥ := by
    rw [Measure.map_apply mf m, ← h A m, ← embed_bot E]
    have q : embed E (ofSet μ (m.preimage mf)) = embed E ⊥ ↔ ofSet μ (m.preimage mf) = ⊥ :=
      ⟨fun e => E.injective (Subtype.ext e),congrArg (embed E)⟩
    rw [q,← le_bot_iff,← ofSet_bot μ]
    change _ ↔ μ.restrict (F ⁻¹' A) ≤ μ.restrict ∅
    rw [restrict_le_iff_event_aeLE μ (m.preimage mf) .empty,ae_le_set,sdiff_empty]
  exact ⟨μ.map F,⟨by rw [Measure.map_apply mf .univ,preimage_univ,measure_univ]⟩,
    ⟨fun r => (test _ (measurableSet_singleton _)).mpr ((atomless_iff z).mp ha r)⟩,
    (random_iff _ _).mpr fun A m => (test A m).mp⟩
end Transport
end InvariantsUniversality.RandomCollapse10B1
