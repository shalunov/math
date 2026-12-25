import IU1851OriginalFrechetCompactCoverEquality

open Set Function
open scoped Cardinal

namespace InvariantsUniversality.Return.CountableSeparation

universe u

def IsCountablyGenerated {N : Type u} (J : PrintedIdeal N) : Prop :=
  ∃ C : ℕ→Set N, Monotone C ∧ ∀ A, A∈J.carrier ↔ ∃ n,A⊆C n

def IsCountableIntersectionOfCountablyGenerated {N : Type u} (I : PrintedIdeal N) : Prop :=
  ∃ J : ℕ→PrintedIdeal N, (∀ n,IsCountablyGenerated (J n)) ∧
    ∀ A,A∈I.carrier ↔ ∀ n,A∈(J n).carrier

def boundedOnIdeal {N : Type u} (j : N→ℕ) : PrintedIdeal N where
  carrier := {A | BoundedOn j A}
  finite_mem := by
    intro A hA
    obtain ⟨k,hk⟩ := (hA.image j).bddAbove
    exact ⟨k,fun x hx => hk ⟨x,hx,rfl⟩⟩
  subset_mem := by
    intro A B hAB hB
    obtain ⟨k,hk⟩ := hB
    exact ⟨k,fun x hx => hk x (hAB hx)⟩
  union_mem := by
    intro A B hA hB
    obtain ⟨a,ha⟩ := hA
    obtain ⟨b,hb⟩ := hB
    refine ⟨max a b,fun x hx => ?_⟩
    exact hx.elim (fun hxA => (ha x hxA).trans (le_max_left _ _))
      (fun hxB => (hb x hxB).trans (le_max_right _ _))

theorem boundedOnIdeal_countablyGenerated {N : Type u} (j : N→ℕ) :
    IsCountablyGenerated (boundedOnIdeal j) := by
  refine ⟨fun n => {x | j x≤n},?_,?_⟩
  · exact fun a b hab _ hx => le_trans hx hab
  · exact fun A => Iff.rfl

theorem countablyGenerated_has_firstGeneratorVector {N : Type u} {J : PrintedIdeal N}
    (hJ : IsCountablyGenerated J) : ∃ j : N→ℕ, ∀ A, A∈J.carrier ↔ BoundedOn j A := by
  classical
  obtain ⟨C,hMon,hC⟩ := hJ
  have hAll (x : N) : ∃ n,x∈C n := by
    obtain ⟨n,hn⟩ := (hC {x}).1 (J.finite_mem (finite_singleton x))
    exact ⟨n,hn (mem_singleton x)⟩
  let j (x : N) := Nat.find (hAll x)
  have hRead (x : N) (n : ℕ) : j x≤n ↔ x∈C n := by
    exact ⟨fun h => hMon h (Nat.find_spec (hAll x)),fun h => Nat.find_min' (hAll x) h⟩
  refine ⟨j,fun A => (hC A).trans ?_⟩
  exact ⟨fun ⟨n,hn⟩ => ⟨n,fun x hx => (hRead x n).2 (hn hx)⟩,
    fun ⟨n,hn⟩ => ⟨n,fun x hx => (hRead x n).1 (hn x hx)⟩⟩

theorem admissibleOmegaVectors_witnessFamily {N : Type u} (I : PrintedIdeal N)
    (hF : IsFrechet I) : OmegaWitnessFamily I {j | AdmissibleOmegaVector I j} := by
  classical
  refine ⟨⟨fun _ => 0,fun A _ => ⟨0,fun _ _ => le_rfl⟩⟩,fun _ h => h,?_⟩
  intro U hU
  by_contra h
  apply hU
  apply (omegaBoundTest_iff_mem_of_frechet I hF U).1
  exact fun j hj => not_not.1 (fun hN => h ⟨j,hj,hN⟩)

theorem omegaWitnessNumber_attained_of_frechet {N : Type u} (I : PrintedIdeal N)
    (hF : IsFrechet I) :
    ∃ J : Set (N→ℕ), OmegaWitnessFamily I J ∧ Cardinal.mk ↑J=omegaWitnessNumber I := by
  have hJ : (omegaWitnessCardinals I).Nonempty :=
    ⟨_,⟨_,admissibleOmegaVectors_witnessFamily I hF,rfl⟩⟩
  exact csInf_mem hJ

theorem printed_1851_m_le_aleph0_iff_countableIntersection
    {N : Type u} (I : PrintedIdeal N) (hF : IsFrechet I) :
    omegaWitnessNumber I ≤ ℵ₀ ↔ IsCountableIntersectionOfCountablyGenerated I := by
  classical
  constructor
  · intro hm
    obtain ⟨J,hJ,hCard⟩ := omegaWitnessNumber_attained_of_frechet I hF
    let _ : Countable J := Cardinal.mk_le_aleph0_iff.1 (hCard.trans_le hm)
    let _ : Nonempty J := hJ.1.to_subtype
    obtain ⟨f,hf⟩ := exists_surjective_nat J
    refine ⟨fun n => boundedOnIdeal (f n).val,fun n => boundedOnIdeal_countablyGenerated _,?_⟩
    intro A
    constructor
    · exact fun hA n => hJ.2.1 (f n).val (f n).property A hA
    · intro hA
      by_contra hN
      obtain ⟨j,hj,hUn⟩ := hJ.2.2 A hN
      obtain ⟨n,hn⟩ := hf ⟨j,hj⟩
      apply hUn
      have hb : BoundedOn (f n).val A := hA n
      rwa [hn] at hb
  · rintro ⟨J,hJ,hInter⟩
    choose j hj using (fun n => countablyGenerated_has_firstGeneratorVector (hJ n))
    let 𝒥 : Set (N→ℕ) := range j
    have hWitness : OmegaWitnessFamily I 𝒥 := by
      refine ⟨⟨j 0,mem_range_self 0⟩,?_,?_⟩
      · rintro _ ⟨n,rfl⟩ A hA
        exact (hj n A).1 ((hInter A).1 hA n)
      · intro U hU
        by_contra h
        apply hU
        apply (hInter U).2
        exact fun n => (hj n U).2 (not_not.1 (fun hn => h ⟨j n,mem_range_self n,hn⟩))
    have hCard : Cardinal.mk ↑𝒥 ≤ ℵ₀ :=
      Cardinal.mk_le_aleph0_iff.2 (Set.countable_coe_iff.2 (countable_range j))
    exact (csInf_le' (show Cardinal.mk ↑𝒥∈omegaWitnessCardinals I from ⟨𝒥,hWitness,rfl⟩)).trans hCard

/-- Literal complements of the original increasing generators.
The removed piece of U would otherwise put U in the same constituent
which was chosen to omit it. -/
theorem printed_1851_countableIntersection_implies_countablySeparated
    {N : Type u} (I : PrintedIdeal N) (hI : IsCountableIntersectionOfCountablyGenerated I) :
    IsCountablySeparated I := by
  classical
  obtain ⟨J,hJ,hInter⟩ := hI
  choose C _ hC using hJ
  refine ⟨fun k => (C (Nat.unpair k).1 (Nat.unpair k).2)ᶜ,?_⟩
  intro A hA U hU
  have hMiss : ∃ n,U∉(J n).carrier := by
    by_contra hn
    exact hU ((hInter U).2 (fun n => not_not.1 (fun h => hn ⟨n,h⟩)))
  obtain ⟨n,hn⟩ := hMiss
  obtain ⟨k,hAk⟩ := (hC n A).1 ((hInter A).1 hA n)
  refine ⟨Nat.pair n k,?_⟩
  simp only [Nat.unpair_pair]
  constructor
  · exact Set.disjoint_left.2 (fun _ hx hxA => hx (hAk hxA))
  · intro hGood
    have hCn : C n k∈(J n).carrier := (hC n (C n k)).2 ⟨k,subset_rfl⟩
    have hInside : U∩C n k∈(J n).carrier := (J n).subset_mem inter_subset_right hCn
    have hOutside : U∩(C n k)ᶜ∈(J n).carrier := (hInter _).1 hGood n
    have hJoin : (U∩C n k)∪(U∩(C n k)ᶜ)=U := by
      rw [← inter_union_distrib_left,union_compl_self,inter_univ]
    exact hn (hJoin ▸ (J n).union_mem hInside hOutside)

#print axioms printed_1851_m_le_aleph0_iff_countableIntersection
#print axioms printed_1851_countableIntersection_implies_countablySeparated

end InvariantsUniversality.Return.CountableSeparation
