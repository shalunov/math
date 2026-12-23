module
public import AntonyanMetrizableHostNumberExact

@[expose] public section
open Set Function Filter TopologicalSpace Cardinal
open scoped Topology Classical Cardinal
universe u v
namespace IU.FixedGroupHosts
noncomputable section

def CompactifiableFixed {X : Type u} [TopologicalSpace X] (A : FixedAction X) : Prop :=
  ∃ Z : CompactActionHost.{max u v}, Z.receives A

def UniversalFixedAt (κ : Cardinal.{u}) (H : CompactActionHost.{u}) : Prop :=
  ∀ (X : Type u) (t : TopologicalSpace X), letI := t
    ∀ A : FixedAction X, WeightAtMost X κ → CompactifiableFixed.{u,v} A → H.receives A

def uliftFlipAction (f : Modulus) : FixedAction (ULift.{u} FlipPoint) where
  act g x := ULift.up ((compactFlipAction f).act g x.down)
  continuity := continuous_uliftUp.comp ((compactFlipAction f).continuity.comp
    (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))
  zero_act x := congrArg ULift.up ((compactFlipAction f).zero_act x.down)
  add_act g h x := congrArg ULift.up ((compactFlipAction f).add_act g h x.down)

def uliftFlipHost (f : Modulus) : CompactActionHost.{u} :=
  ⟨ULift.{u} FlipPoint,inferInstance,Homeomorph.ulift.symm.compactSpace,Homeomorph.ulift.symm.t2Space,
    uliftFlipAction f⟩

theorem uliftFlip_weight (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    WeightAtMost (ULift.{u} FlipPoint) κ := by
  let _ : CompactSpace (ULift.{u} FlipPoint) := Homeomorph.ulift.symm.compactSpace
  let _ : MetrizableSpace (ULift.{u} FlipPoint) := Homeomorph.ulift.isEmbedding.metrizableSpace
  let _ : MetricSpace (ULift.{u} FlipPoint) := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨B,hB,hB'⟩ := weightAtMost_aleph0_of_secondCountable (ULift.{u} FlipPoint)
  exact ⟨B,hB,hB'.trans hκ⟩

theorem universal_fixed_weight_lower (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ)
    (H : CompactActionHost.{u}) (hW : H.weightAtMost κ) (hU : UniversalFixedAt.{u,v} κ H) :
    Cardinal.lift.{u} dominatingNumber ≤ κ := by
  let _ : TopologicalSpace H.carrier := H.topology
  let _ : CompactSpace H.carrier := H.compact
  let _ : T2Space H.carrier := H.separated
  obtain ⟨I,u,hI,hu⟩ := compactification_scalar_basis (Topology.IsEmbedding.id (X := H.carrier)) hκ hW
  choose m hm using fun (i : I) (n : ℕ) => compact_scalar_tail H.action (u i) (gridTestBudget n)
    (gridTestBudget_pos n)
  refine (dominatingNumber_index_le m ?_).trans hI
  intro f
  by_contra! h
  have hc : CompactifiableFixed.{u,v} (uliftFlipAction.{u} f) := by
    refine ⟨uliftFlipHost.{max u v} f,fun x => ULift.up x.down,
      Homeomorph.ulift.symm.isEmbedding.comp Homeomorph.ulift.isEmbedding,fun _ _ => rfl⟩
  obtain ⟨J,hJ,heq⟩ := hU (ULift.{u} FlipPoint) inferInstance (uliftFlipAction f) (uliftFlip_weight κ hκ) hc
  let j : FlipPoint → H.carrier := J ∘ ULift.up
  have hj : Topology.IsEmbedding j := hJ.comp Homeomorph.ulift.symm.isEmbedding
  have hj' (g : FlipGroup) (x : FlipPoint) :
      j ((compactFlipAction f).act g x) = H.action.act g (j x) := heq g (ULift.up x)
  have hsep : j (Sum.inl 0) ≠ j (Sum.inl 1) := by
    intro he
    exact zero_ne_one (Sum.inl.inj (hj.injective he))
  obtain ⟨i,hi⟩ := scalarGenerates_separates hu hsep
  exact hi (scalar_flip_endpoints_equal H.action (u i) f (m i) j hj.continuous hj' (hm i)
    (fun hc => h i (hc.mono fun _ hn => not_lt_of_ge hn)))

theorem universal_fixed_weight_upper (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ)
    (hD : Cardinal.lift.{u} dominatingNumber ≤ κ) :
    ∃ H : CompactActionHost.{u}, H.weightExactly κ ∧ UniversalFixedAt.{u,v} κ H := by
  obtain ⟨D,hD',hdom⟩ := pointwise_dominating_menu
  let S := D × κ.out
  let P := κ.out
  let m (s : S) := s.1.val
  have hS : Cardinal.mk S ≤ κ := by
    rw [show Cardinal.mk S = Cardinal.mk (D × κ.out) from rfl,Cardinal.mk_prod]
    simp only [Cardinal.lift_id',Cardinal.mk_out]
    exact (mul_le_mul' ((Cardinal.lift_le.mpr hD').trans hD) le_rfl).trans_eq (Cardinal.mul_eq_self hκ)
  refine ⟨padHost (P := P) m,padHost_weightExactly m hκ hS (Cardinal.mk_out κ),?_⟩
  intro X t A hX hC
  let _ : TopologicalSpace X := t
  obtain ⟨Y,J,hJ,hJ'⟩ := hC
  let _ : TopologicalSpace Y.carrier := Y.topology
  let _ : CompactSpace Y.carrier := Y.compact
  let _ : T2Space Y.carrier := Y.separated
  let _ : T2Space X := hJ.t2Space
  obtain ⟨I,f,hI,hf⟩ := compactification_scalar_basis hJ hκ hX
  choose r hr using fun i => scalarProfile_exists Y.action (f i)
  choose s hs hs' using fun i => hdom (r i)
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp (hI.trans_eq (Cardinal.mk_out κ).symm)
  let e : I ↪ S := ⟨fun i => (⟨s i,hs i⟩,j i),fun _ _ he => j.injective (congrArg Prod.snd he)⟩
  refine allocate_profiles (P := P) m A Y.action J hJ.continuous hJ' f hf e ?_
  intro i n g hg y
  exact hr i n g (tailGroup_antitone (hs' i n) hg) y

theorem antonyan_fixed_weight_iff (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    (∃ H : CompactActionHost.{u}, H.weightExactly κ ∧ UniversalFixedAt.{u,v} κ H) ↔
      Cardinal.lift.{u} dominatingNumber ≤ κ :=
  ⟨fun ⟨H,hW,hU⟩ => universal_fixed_weight_lower κ hκ H hW.1 hU,
    universal_fixed_weight_upper κ hκ⟩

/-- Theorem 17.11.1: literal acting group, both compact metrizable joint-number
    clauses and all infinite weights for one compact host. -/
theorem antonyan_fixed_group_hosts :
    UniformlyLindelofFixed FlipGroup ∧ WeightExactly FlipGroup ℵ₀ ∧
    (∃ (I : Type) (H : I → CompactActionHost.{0}), Cardinal.mk I = dominatingNumber ∧
      (∀ i, (H i).metrizable) ∧
      ∀ (X : Type u) (t : TopologicalSpace X), letI := t
        ∀ A : FixedAction X, SecondCountableTopology X →
          (∃ C : CompactActionHost.{v}, C.receives A) → ∃ i, (H i).receives A) ∧
    (∀ (I : Type u) (H : I → CompactActionHost.{v}),
      (∀ i, (H i).metrizable) →
      (∀ f : Modulus, ∃ i, (H i).receives (compactFlipAction f)) →
        Cardinal.lift.{u} dominatingNumber ≤ Cardinal.mk I) ∧
    (∀ κ : Cardinal.{u}, ℵ₀ ≤ κ →
      ((∃ H : CompactActionHost.{u}, H.weightExactly κ ∧ UniversalFixedAt.{u,v} κ H) ↔
        Cardinal.lift.{u} dominatingNumber ≤ κ)) :=
  ⟨flipGroup_uniformlyLindelof,flipGroup_weight,second_countable_compactifiable_cover_upper,
    fun _ H => compact_hosts_cover_flips_lower H,antonyan_fixed_weight_iff⟩

#print axioms antonyan_fixed_group_hosts
#print axioms antonyan_fixed_weight_iff
end
end IU.FixedGroupHosts
