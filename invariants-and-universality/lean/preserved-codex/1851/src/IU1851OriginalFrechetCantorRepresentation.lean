import IU1851CantorAccumulationKernel

open Set Filter Function
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

/-- The printed ideals contain every finite set and may be improper. -/
structure PrintedIdeal (N : Type*) where
  carrier : Set (Set N)
  finite_mem : ∀ {A : Set N}, A.Finite → A∈carrier
  subset_mem : ∀ {A B : Set N}, A⊆B → B∈carrier → A∈carrier
  union_mem : ∀ {A B : Set N}, A∈carrier → B∈carrier → A∪B∈carrier

def orthogonal {N : Type*} (I : Set (Set N)) : Set (Set N) :=
  {B | ∀ A∈I, (A∩B).Finite}

def IsFrechet {N : Type*} (I : PrintedIdeal N) : Prop :=
  I.carrier = orthogonal (orthogonal I.carrier)

def IsCountablySeparated {N : Type*} (I : PrintedIdeal N) : Prop :=
  ∃ C : ℕ → Set N, ∀ A∈I.carrier, ∀ U∉I.carrier,
    ∃ k, Disjoint (C k) A ∧ U∩C k∉I.carrier

theorem orthogonal_subset_mem {N : Type*} {I : Set (Set N)} {A B : Set N}
    (h : A⊆B) (hB : B∈orthogonal I) : A∈orthogonal I :=
  fun U hU => (hB U hU).subset (inter_subset_inter_right U h)

theorem exists_infinite_orthogonal_subset {N : Type*} (I : PrintedIdeal N)
    (hF : IsFrechet I) {U : Set N} (hU : U∉I.carrier) :
    ∃ V⊆U, V∈orthogonal I.carrier ∧ V.Infinite := by
  classical
  by_contra h
  apply hU
  change I.carrier = orthogonal (orthogonal I.carrier) at hF
  rw [hF]
  intro B hB
  by_contra hFin
  exact h ⟨B∩U,inter_subset_right,orthogonal_subset_mem inter_subset_left hB,hFin⟩

structure CantorRepresentation {N : Type*} (I : PrintedIdeal N) where
  e : N → Cantor
  injective : Injective e
  discrete : IsDiscrete (range e)
  H : Set Cantor
  P : Set Cantor
  disjoint : Disjoint H P
  full : H∪P = accumulation e univ
  accumulation_nonempty : (accumulation e univ).Nonempty
  ideal_iff : ∀ A, A∈I.carrier ↔ accumulation e A⊆H
  orthogonal_iff : ∀ A, A∈orthogonal I.carrier ↔ accumulation e A⊆P

noncomputable def separatorCode {N : Type*} [Encodable N] (C : ℕ → Set N) (x : N)
    (k : ℕ) : Bool := by
  classical
  exact if (Nat.unpair k).1=0 then decide (x∈C (Nat.unpair k).2)
    else decide (Encodable.encode x=(Nat.unpair k).2)

theorem separatorCode_mem {N : Type*} [Encodable N] (C : ℕ → Set N) (k : ℕ) (x : N) :
    separatorCode C x∈coordCylinder (Nat.pair 0 k) true ↔ x∈C k := by
  classical
  simp [coordCylinder,separatorCode,Nat.unpair_pair]

theorem separatorCode_singleton {N : Type*} [Encodable N] (C : ℕ → Set N) (x y : N) :
    separatorCode C y∈coordCylinder (Nat.pair 1 (Encodable.encode x)) true ↔ y=x := by
  classical
  simp [coordCylinder,separatorCode,Nat.unpair_pair,Encodable.encode_injective.eq_iff]

theorem separatorCode_injective {N : Type*} [Encodable N] (C : ℕ → Set N) :
    Injective (separatorCode C) := by
  intro x y h
  have hx := (separatorCode_singleton C x x).2 rfl
  rw [h] at hx
  exact ((separatorCode_singleton C x y).1 hx).symm

theorem separatorCode_discrete {N : Type*} [Encodable N] (C : ℕ → Set N) :
    IsDiscrete (range (separatorCode C)) := by
  refine isDiscrete_iff_forall_mem_exists_isOpen.2 ?_
  rintro _ ⟨x,rfl⟩
  let U := coordCylinder (Nat.pair 1 (Encodable.encode x)) true
  refine ⟨U,(isClopen_coordCylinder _ _).isOpen,?_⟩
  ext z
  constructor
  · rintro ⟨hz,⟨y,rfl⟩⟩
    exact mem_singleton_iff.2 (congrArg (separatorCode C) ((separatorCode_singleton C x y).1 hz))
  · intro hz
    have hzx : z=separatorCode C x := mem_singleton_iff.1 hz
    subst z
    exact ⟨(separatorCode_singleton C x x).2 rfl,mem_range_self x⟩

/-- Encode the chosen separators and singletons on distinct Cantor
coordinates. H and P are the actual unions of accumulation sets of the
original ideal and its true orthogonal. -/
theorem cantorRepresentation_of_countablySeparated {N : Type*} [Countable N] [Infinite N]
    (I : PrintedIdeal N) (hF : IsFrechet I) (hS : IsCountablySeparated I) :
    Nonempty (CantorRepresentation I) := by
  classical
  obtain ⟨C,hC⟩ := hS
  let _ : Encodable N := Encodable.ofCountable N
  let e := separatorCode C
  have he : Injective e := separatorCode_injective C
  have hd : IsDiscrete (range e) := separatorCode_discrete C
  let H := ⋃ A : {A : Set N // A∈I.carrier}, accumulation e A.val
  let P := ⋃ B : {B : Set N // B∈orthogonal I.carrier}, accumulation e B.val
  have hDis : Disjoint H P := by
    apply Set.disjoint_left.2
    intro p hpH hpP
    obtain ⟨A,hA⟩ := mem_iUnion.1 hpH
    obtain ⟨B,hB⟩ := mem_iUnion.1 hpP
    have hpK : p∈accumulation e univ := accumulation_mono (Set.subset_univ _) hB
    obtain ⟨U,hUB,hUInf,hUPrime⟩ :=
      exists_infinite_subset_with_exact_accumulation hB
        (accumulation_univ_avoids_discrete_range hd hpK)
    have hUNeg : U∉I.carrier := by
      intro hU
      have hf := B.property U hU
      rw [inter_eq_left.mpr hUB] at hf
      exact hUInf hf
    obtain ⟨k,hSep,hNot⟩ := hC A.val A.property U hUNeg
    have hInf : (U∩C k).Infinite := fun hf => hNot (I.finite_mem hf)
    obtain ⟨q,hq⟩ := accumulation_nonempty_of_infinite he hInf
    have hqU : q∈accumulation e U := accumulation_mono inter_subset_left hq
    have hqp : q=p := mem_singleton_iff.1 (hUPrime ▸ hqU)
    let V := coordCylinder (Nat.pair 0 k) true
    have hV : IsClopen V := isClopen_coordCylinder _ _
    have hInto : e '' (U∩C k)⊆V := by
      rintro _ ⟨x,hx,rfl⟩
      exact (separatorCode_mem C k x).2 hx.2
    have hOut : e '' A.val⊆Vᶜ := by
      rintro _ ⟨x,hx,rfl⟩
      intro h
      exact (Set.disjoint_left.1 hSep ((separatorCode_mem C k x).1 h)) hx
    have hpV : p∈V := hqp ▸ (closure_minimal hInto hV.isClosed (accumulationSet_subset_closure _ hq))
    have hpNV : p∈Vᶜ :=
      closure_minimal hOut hV.isOpen.isClosed_compl (accumulationSet_subset_closure _ hA)
    exact hpNV hpV
  have hFull : H∪P=accumulation e univ := by
    apply Set.Subset.antisymm
    · intro p hp
      rcases hp with hp | hp
      · obtain ⟨A,hA⟩ := mem_iUnion.1 hp
        exact accumulation_mono (Set.subset_univ _) hA
      · obtain ⟨A,hA⟩ := mem_iUnion.1 hp
        exact accumulation_mono (Set.subset_univ _) hA
    · intro p hp
      obtain ⟨U,_,_,hUP⟩ :=
        exists_infinite_subset_with_exact_accumulation hp
          (accumulation_univ_avoids_discrete_range hd hp)
      by_cases hUI : U∈I.carrier
      · exact Or.inl (mem_iUnion.2 ⟨⟨U,hUI⟩,hUP.symm ▸ mem_singleton p⟩)
      · obtain ⟨V,hVU,hVO,hVInf⟩ := exists_infinite_orthogonal_subset I hF hUI
        obtain ⟨q,hq⟩ := accumulation_nonempty_of_infinite he hVInf
        have hqU : q∈accumulation e U := accumulation_mono hVU hq
        have hqp : q=p := mem_singleton_iff.1 (hUP ▸ hqU)
        exact Or.inr (mem_iUnion.2 ⟨⟨V,hVO⟩,hqp ▸ hq⟩)
  have hKNonempty : (accumulation e univ).Nonempty :=
    accumulation_nonempty_of_infinite he Set.infinite_univ
  refine ⟨⟨e,he,hd,H,P,hDis,hFull,hKNonempty,?_,?_⟩⟩
  · intro A
    constructor
    · exact fun h p hp => mem_iUnion.2 ⟨⟨A,h⟩,hp⟩
    · intro hA
      by_contra hnA
      obtain ⟨B,hBA,hBO,hBInf⟩ := exists_infinite_orthogonal_subset I hF hnA
      obtain ⟨p,hp⟩ := accumulation_nonempty_of_infinite he hBInf
      exact (Set.disjoint_left.1 hDis (hA (accumulation_mono hBA hp)))
        (mem_iUnion.2 ⟨⟨B,hBO⟩,hp⟩)
  · intro A
    constructor
    · exact fun h p hp => mem_iUnion.2 ⟨⟨A,h⟩,hp⟩
    · intro hA B hBI
      by_contra hFin
      obtain ⟨p,hp⟩ := accumulation_nonempty_of_infinite he
        (show (B∩A).Infinite from hFin)
      have hpH : p∈H := mem_iUnion.2 ⟨⟨B,hBI⟩,accumulation_mono inter_subset_left hp⟩
      exact (Set.disjoint_left.1 hDis hpH) (hA (accumulation_mono inter_subset_right hp))

/-- Enumerate finite clopen cylinders. The separator comes from the
original representation, not an auxiliary separating topology on N. -/
theorem countablySeparated_of_cantorRepresentation {N : Type*}
    (I : PrintedIdeal N) (R : CantorRepresentation I) : IsCountablySeparated I := by
  classical
  let C (k : ℕ) := R.e ⁻¹' finiteCylinder
    ((Encodable.decode (α:=Finset (ℕ×Bool)) k).getD ∅)
  refine ⟨C,?_⟩
  intro A hAI U hU
  have notSub : ¬ accumulation R.e U⊆R.H := fun h => hU ((R.ideal_iff U).2 h)
  obtain ⟨p,hpU,hpNH⟩ := not_subset.1 notSub
  have hpK : p∈accumulation R.e univ := accumulation_mono (Set.subset_univ _) hpU
  have hpUnion : p∈R.H ∨ p∈R.P := show p∈R.H∪R.P from R.full.symm ▸ hpK
  have hpP : p∈R.P := hpUnion.resolve_left hpNH
  have hpOut : p∉range R.e := accumulation_univ_avoids_discrete_range R.discrete hpK
  have hpNotCl : p∉closure (R.e '' A) := by
    rw [closure_eq_union_accumulationSet]
    rintro (⟨a,_,ha⟩ | h)
    · exact hpOut ⟨a,ha⟩
    · exact hpNH (((R.ideal_iff A).1 hAI) h)
  obtain ⟨F,hpF,hF⟩ := exists_finiteCylinder_subset_of_mem_nhds
    (isClosed_closure.isOpen_compl.mem_nhds hpNotCl)
  let k := Encodable.encode F
  have hRead : C k = R.e ⁻¹' finiteCylinder F := by
    simp only [C,k,Encodable.encodek,Option.getD_some]
  refine ⟨k,?_,?_⟩
  · rw [hRead]
    apply Set.disjoint_left.2
    intro x hx hxA
    exact (hF hx) (subset_closure (mem_image_of_mem R.e hxA))
  · rw [hRead]
    intro hI
    have hP' := accumulation_inter_preimage_of_isOpen
      (isClopen_finiteCylinder F).isOpen hpF hpU
    have hH := ((R.ideal_iff _).1 hI) hP'
    exact (Set.disjoint_left.1 R.disjoint hH) hpP

/-- The first exact original assertion of Theorem 18.5.1. -/
theorem printed_1851_countableSeparation_cantor_iff {N : Type*} [Countable N] [Infinite N]
    (I : PrintedIdeal N) (hF : IsFrechet I) :
    IsCountablySeparated I ↔ Nonempty (CantorRepresentation I) :=
  ⟨cantorRepresentation_of_countablySeparated I hF,
    fun ⟨R⟩ => countablySeparated_of_cantorRepresentation I R⟩

#print axioms printed_1851_countableSeparation_cantor_iff

end InvariantsUniversality.Return.CountableSeparation
