import IUBorelCategoryStock

namespace InvariantsUniversality.BorelCategory
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section

universe u v
variable {Z : Type u} [TopologicalSpace Z] [SecondCountableTopology Z]

structure SigmaSmall (Z : Type u) where
  small : Set Z→Prop
  empty : small ∅
  mono : ∀ ⦃A B : Set Z⦄,A⊆B→small B→small A
  iUnion : ∀ (A : ℕ→Set Z),(∀ n,small (A n))→small (⋃ n,A n)

def smallOpenCoalescence (I : SigmaSmall Z) : Set Z :=
  ⋃ U : {U : Set Z // IsOpen U ∧ I.small U},U.val

def positiveCore (I : SigmaSmall Z) : Set Z := (smallOpenCoalescence I)ᶜ

omit [SecondCountableTopology Z] in
theorem smallOpenCoalescence_open (I : SigmaSmall Z) : IsOpen (smallOpenCoalescence I) :=
  isOpen_iUnion fun U=>U.property.1

theorem smallOpenCoalescence_small (I : SigmaSmall Z) : I.small (smallOpenCoalescence I) := by
  let A := {U : Set Z // IsOpen U ∧ I.small U}
  let : Nonempty A := ⟨⟨∅,isOpen_empty,I.empty⟩⟩
  obtain ⟨f,hf⟩ := (HereditarilyLindelofSpace.isLindelof (smallOpenCoalescence I)).indexed_countable_subcover
    (fun U : A=>U.val) (fun U=>U.property.1) subset_rfl
  exact I.mono hf (I.iUnion (fun n=>(f n).val) (fun n=>(f n).property.2))

omit [SecondCountableTopology Z] in
theorem positiveCore_closed (I : SigmaSmall Z) : IsClosed (positiveCore I) :=
  (smallOpenCoalescence_open I).isClosed_compl

theorem positiveCore_hits_iff (I : SigmaSmall Z) {U : Set Z} (hU : IsOpen U) :
    (U∩positiveCore I).Nonempty ↔ ¬I.small U := by
  constructor
  · rintro ⟨z,hz,hK⟩ h
    exact hK (mem_iUnion.mpr ⟨⟨U,hU,h⟩,hz⟩)
  · intro h
    by_contra hh
    apply h
    exact I.mono (fun z hz=>by
      by_contra hz'
      exact hh ⟨z,hz,hz'⟩) (smallOpenCoalescence_small I)

theorem positiveCore_nonempty (I : SigmaSmall Z) (hI : ¬I.small univ) :
    (positiveCore I).Nonempty := by
  have hU := (positiveCore_hits_iff I isOpen_univ).mpr hI
  simpa only [univ_inter] using hU

omit [SecondCountableTopology Z] in
theorem positiveCore_subset_closed (I : SigmaSmall Z) {K : Set Z}
    (hK : IsClosed K) (hSmall : I.small Kᶜ) : positiveCore I ⊆ K := by
  intro x hx
  by_contra h
  exact hx (mem_iUnion.mpr ⟨⟨Kᶜ,hK.isOpen_compl,hSmall⟩,h⟩)

end
end InvariantsUniversality.BorelCategory

#print axioms InvariantsUniversality.BorelCategory.positiveCore_hits_iff
