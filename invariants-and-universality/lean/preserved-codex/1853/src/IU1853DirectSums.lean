import IU1853PrintedPolar

open Set Function MeasureTheory
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

universe u v

variable {ι : Type v} {N : ι → Type u}

/-- Each point of the partition has one tag and one local coordinate. -/
def sumSection (A : Set (Σ i, N i)) (i : ι) : Set (N i) := Sigma.mk i ⁻¹' A

def occupied (A : Set (Σ i, N i)) : Set ι := Sigma.fst '' A

/-- Membership is tested section by section, allowing infinitely many occupied pieces. -/
def idealSum (J : ∀ i, PrintedIdeal (N i)) : PrintedIdeal (Σ i, N i) where
  carrier := {A | ∀ i, sumSection A i ∈ (J i).carrier}
  finite_mem := by
    intro A hA i
    exact (J i).finite_mem (hA.preimage sigma_mk_injective.injOn)
  subset_mem := by
    intro A B hAB hB i
    exact (J i).subset_mem (preimage_mono hAB) (hB i)
  union_mem := by
    intro A B hA hB i
    exact (J i).union_mem (hA i) (hB i)

theorem single_piece_mem_idealSum (J : ∀ i, PrintedIdeal (N i)) {i : ι}
    {B : Set (N i)} (hB : B ∈ (J i).carrier) :
    Sigma.mk i '' B ∈ (idealSum J).carrier := by
  intro j
  by_cases e : j = i
  · subst j
    unfold sumSection
    rwa [preimage_image_eq _ sigma_mk_injective]
  · apply (J j).finite_mem
    apply (finite_empty : (∅ : Set (N j)).Finite).subset
    rintro x ⟨y,_,h⟩
    exact (e (Sigma.mk.inj h).1.symm).elim

/-- Taking one point from each occupied piece gives a member of the
direct sum. Its intersection with A must be finite if A is in the polar. -/
theorem finite_occupied_of_mem_polar_sum {J : ∀ i, PrintedIdeal (N i)}
    {A : Set (Σ i, N i)} (hA : A ∈ (polar (idealSum J)).carrier) :
    (occupied A).Finite := by
  classical
  have hp (i : occupied A) : ∃ x ∈ A, x.fst = i.val := i.property
  choose p hmem htag using hp
  have hT : range p ∈ (idealSum J).carrier := by
    intro i
    apply (J i).finite_mem
    apply Set.Subsingleton.finite
    rintro x ⟨j,hj⟩ y ⟨k,hk⟩
    have ej : j.val = i := (htag j).symm.trans (congrArg Sigma.fst hj)
    have ek : k.val = i := (htag k).symm.trans (congrArg Sigma.fst hk)
    have e : j = k := Subtype.ext (ej.trans ek.symm)
    subst k
    exact sigma_mk_injective (hj.symm.trans hk)
  have hf : (range p ∩ A).Finite := hA _ hT
  apply (hf.image Sigma.fst).subset
  intro i hi
  let j : occupied A := ⟨i,hi⟩
  exact ⟨p j,⟨mem_range_self j,hmem j⟩,htag j⟩

/-- Only the polar has the additional finite support requirement. -/
theorem mem_polar_idealSum_iff (J : ∀ i, PrintedIdeal (N i)) (A : Set (Σ i, N i)) :
    A ∈ (polar (idealSum J)).carrier ↔
      (occupied A).Finite ∧ A ∈ (idealSum (fun i => polar (J i))).carrier := by
  constructor
  · intro hA
    refine ⟨finite_occupied_of_mem_polar_sum hA,?_⟩
    intro i B hB
    have hf := hA _ (single_piece_mem_idealSum J hB)
    apply (finite_image_iff (f := Sigma.mk i) sigma_mk_injective.injOn).1
    apply hf.subset
    rintro _ ⟨x,⟨hx,hxA⟩,rfl⟩
    exact ⟨mem_image_of_mem _ hx,hxA⟩
  · rintro ⟨hs,hA⟩ B hB
    let T (i : ι) := Sigma.mk i '' (sumSection B i ∩ sumSection A i)
    have ht (i : ι) : (T i).Finite := (hA i _ (hB i)).image _
    apply (hs.biUnion (fun i _ => ht i)).subset
    rintro ⟨i,x⟩ h
    exact mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨mem_image_of_mem Sigma.fst h.2,⟨x,h,rfl⟩⟩⟩

theorem idealSum_isFrechet {J : ∀ i, PrintedIdeal (N i)} (h : ∀ i, IsFrechet (J i)) :
    IsFrechet (idealSum J) := by
  apply Set.Subset.antisymm
  · intro A hA B hB
    rw [inter_comm]
    exact hB A hA
  · intro A hA i
    rw [← polar_polar_carrier (h i)]
    intro B hB
    have hs : (occupied (Sigma.mk i '' B)).Finite := by
      apply (finite_singleton i).subset
      rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
      exact mem_singleton _
    have hb := (mem_polar_idealSum_iff J _).2
      ⟨hs,single_piece_mem_idealSum (fun j => polar (J j)) hB⟩
    have hf := hA _ hb
    apply (finite_image_iff (f := Sigma.mk i) sigma_mk_injective.injOn).1
    apply hf.subset
    rintro _ ⟨x,⟨hx,hxA⟩,rfl⟩
    exact ⟨mem_image_of_mem _ hx,hxA⟩

section Borel

variable [Countable ι] [∀ i, Countable (N i)]

theorem measurableSet_idealSum {J : ∀ i, PrintedIdeal (N i)}
    (h : ∀ i, MeasurableSet (analyticIdealCodes (J i))) :
    MeasurableSet (analyticIdealCodes (idealSum J)) := by
  let read (i : ι) (a : (Σ i, N i) → Bool) : N i → Bool := fun x => a ⟨i,x⟩
  have hc (i : ι) : Continuous (read i) :=
    continuous_pi fun x => continuous_apply (A := fun _ : (Σ i, N i) => Bool) ⟨i,x⟩
  have e : analyticIdealCodes (idealSum J) = ⋂ i, read i ⁻¹' analyticIdealCodes (J i) := by
    ext a
    rw [mem_iInter]
    rfl
  rw [e]
  exact MeasurableSet.iInter fun i => (h i).preimage (hc i).measurable

theorem measurableSet_finite_occupied :
    MeasurableSet {a : (Σ i, N i) → Bool | (occupied (bitSubset a)).Finite} := by
  classical
  let S (F : Finset ι) := {x : (Σ i, N i) | x.fst ∈ F}
  have e : {a : (Σ i, N i) → Bool | (occupied (bitSubset a)).Finite} =
      ⋃ F : Finset ι, {a | bitSubset a ⊆ S F} := by
    ext a
    constructor
    · intro hf
      change (occupied (bitSubset a)).Finite at hf
      exact mem_iUnion.2 ⟨hf.toFinset,fun _ hx =>
        hf.mem_toFinset.2 (mem_image_of_mem Sigma.fst hx)⟩
    · intro h
      obtain ⟨F,hF⟩ := mem_iUnion.1 h
      apply F.finite_toSet.subset
      rintro _ ⟨x,hx,rfl⟩
      exact hF hx
  rw [e]
  exact MeasurableSet.iUnion fun F => (isClosed_bitSubset_subset (S F)).measurableSet

theorem measurableSet_polar_idealSum {J : ∀ i, PrintedIdeal (N i)}
    (h : ∀ i, MeasurableSet (analyticIdealCodes (polar (J i)))) :
    MeasurableSet (analyticIdealCodes (polar (idealSum J))) := by
  have e : analyticIdealCodes (polar (idealSum J)) =
      {a : (Σ i, N i) → Bool | (occupied (bitSubset a)).Finite} ∩
        analyticIdealCodes (idealSum (fun i => polar (J i))) := by
    ext a
    exact mem_polar_idealSum_iff J (bitSubset a)
  rw [e]
  exact measurableSet_finite_occupied.inter (measurableSet_idealSum h)

end Borel

#print axioms mem_polar_idealSum_iff
#print axioms idealSum_isFrechet
#print axioms measurableSet_idealSum
#print axioms measurableSet_polar_idealSum

end InvariantsUniversality.Return.CountableSeparation
