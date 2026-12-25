import IUGregoryActualBorelHostPinPull
import IUGregoryActualBranchwiseRosterPin

namespace InvariantsUniversality.GregoryPairs
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment
open InvariantsUniversality.HomogeneousHost
open scoped Classical
universe b q

/-- The raw array presentation, including repeats and finite ranges.
The printed nonempty injective host is its actual subtype later. -/
def rawRangeSetoid : Setoid ValueList where
  r x y := range x=range y
  iseqv := ⟨fun _=>rfl,fun e=>e.symm,fun e f=>e.trans f⟩

def firstJumpComparable (x y : ValueList) : Prop :=
  range x⊆range y ∨ range y⊆range x

theorem firstJump_comparable_invariant (x x' y y' : ValueList)
    (h : rawRangeSetoid.r x x') (k : rawRangeSetoid.r y y') :
    firstJumpComparable x y ↔ firstJumpComparable x' y' := by
  change range x=range x' at h
  change range y=range y' at k
  unfold firstJumpComparable
  rw [h,k]

theorem firstJump_rangeInclusion_borel :
    MeasurableSet {p : ValueList×ValueList | range p.1⊆range p.2} := by
  have exactRows : {p : ValueList×ValueList | range p.1⊆range p.2} =
      ⋂ i : ℕ,⋃ j : ℕ,{p : ValueList×ValueList | p.1 i=p.2 j} := by
    ext p
    simp only [mem_ofPred_eq,mem_iInter,mem_iUnion]
    constructor
    · intro h i
      obtain ⟨j,e⟩ := h (mem_range_self i)
      exact ⟨j,e.symm⟩
    · intro h a ha
      obtain ⟨i,rfl⟩ := ha
      obtain ⟨j,e⟩ := h i
      exact ⟨j,e.symm⟩
  rw [exactRows]
  exact MeasurableSet.iInter fun i=>MeasurableSet.iUnion fun j=>
    measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)

theorem firstJump_comparable_borel :
    MeasurableSet {p : ValueList×ValueList | firstJumpComparable p.1 p.2} :=
  firstJump_rangeInclusion_borel.union (firstJump_rangeInclusion_borel.preimage measurable_swap)

theorem measurable_rawRangeSetoid :
    MeasurableSet {p : ValueList×ValueList | rawRangeSetoid.r p.1 p.2} := by
  have e : {p : ValueList×ValueList | rawRangeSetoid.r p.1 p.2} =
      {p : ValueList×ValueList | range p.1⊆range p.2} ∩
        {p : ValueList×ValueList | range p.2⊆range p.1} := by
    ext p
    exact le_antisymm_iff
  rw [e]
  exact firstJump_rangeInclusion_borel.inter
    (firstJump_rangeInclusion_borel.preimage measurable_swap)

/-- The same ordinary Borel comparability color works at every
complete Boolean level. The strict and positive homogeneous
cases both reuse the independently checked roster theorem. -/
theorem firstJump_homogeneous_range_restriction_pinned
    {B : Type b} {Q : Type q} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra Q]
    [Nontrivial B] (C : HostBorelCoding ValueList) (P : IndependentBooleanProduct B B Q)
    (H : Set ValueList) (h : HomogeneousOn rawRangeSetoid.r firstJumpComparable H) :
    HostBooleanPinnedOn C P rawRangeSetoid.r H := by
  intro V inH coherent
  obtain ⟨L,read⟩ := exists_BorelReadBank C.backBorel
  let K := C.code '' H
  have hK :
      (∀ x∈K,∀ y∈K,¬(range (L.read x)⊂range (L.read y))) ∨
        (∀ x∈K,∀ y∈K,range (L.read x)⊆range (L.read y)∨range (L.read y)⊆range (L.read x)) := by
    rcases h with anti|chain
    · left
      intro x hx y hy
      change x∈C.code '' H at hx
      change y∈C.code '' H at hy
      rw [read]
      intro strict
      have ne := (Set.ssubset_iff_subset_ne.mp strict).2
      have sub := (Set.ssubset_iff_subset_ne.mp strict).1
      exact (anti (C.back x) (C.back_image_mem hx) (C.back y) (C.back_image_mem hy) ne)
        (Or.inl sub)
    · right
      intro x hx y hy
      change x∈C.code '' H at hx
      change y∈C.code '' H at hy
      rw [read]
      by_cases e : rawRangeSetoid.r (C.back x) (C.back y)
      · change range (C.back x)=range (C.back y) at e
        exact Or.inl e.le
      · exact chain (C.back x) (C.back_image_mem hx) (C.back y) (C.back_image_mem hy) e
  have eq : ForcesBorel (pairedName P V V)
      {z | range (L.read (evenRead z))=range (L.read (oddRead z))} := by
    rw [read]
    exact coherent
  obtain ⟨p,hp,pin⟩ := force_roster_pin_either_color P V L K inH eq hK
  change p∈C.code '' H at hp
  obtain ⟨a,ha,rfl⟩ := hp
  refine ⟨a,ha,?_⟩
  rw [read, C.back_code a] at pin
  exact pin

end InvariantsUniversality.GregoryPairs

#print axioms InvariantsUniversality.GregoryPairs.firstJump_homogeneous_range_restriction_pinned
