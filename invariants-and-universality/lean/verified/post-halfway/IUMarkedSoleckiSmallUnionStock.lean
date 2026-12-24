import IUMarkedSoleckiPartialRKStock

namespace InvariantsUniversality.MarkedFreeze.Solecki
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open ExhaustionRoster (FiniteRows RKRowMap)
open scoped Classical Topology
noncomputable section

variable {I : BorelNatIdeal} {A : ℕ→Set Cantor} (W : ∀ n,SmallWitness I (A n))

def completeCellIndex (i : ℕ) : ℕ×ℕ :=
  if h : ∃ p : ℕ×ℕ,i∈(cellFor W p).sites W then h.choose else (i,0)

theorem completeCellIndex_actual {i : ℕ} {p : ℕ×ℕ} (h : i∈(cellFor W p).sites W) :
    completeCellIndex W i=p := by
  have h' : ∃ p : ℕ×ℕ,i∈(cellFor W p).sites W := ⟨p,h⟩
  rw [completeCellIndex,dite_eq_left h']
  exact cell_site_unique W _ _ i h'.choose_spec h

theorem completeCellIndex_finite (p : ℕ×ℕ) :
    ((completeCellIndex W) ⁻¹' {p}).Finite := by
  refine ((cellFor W p).sites W).finite_toSet.union (finite_singleton p.1) |>.subset ?_
  intro i hi
  have he : completeCellIndex W i=p := hi
  by_cases h : ∃ q : ℕ×ℕ,i∈(cellFor W q).sites W
  · rw [completeCellIndex,dite_eq_left h] at he
    exact Or.inl (he ▸ h.choose_spec)
  · rw [completeCellIndex,dite_eq_right h] at he
    exact Or.inr (congrArg Prod.fst he)

theorem cellUnion_sub_preimage (D : Set (ℕ×ℕ)) :
    cellUnion W D ⊆ completeCellIndex W ⁻¹' D := by
  intro i hi
  obtain ⟨p,hp⟩ := mem_iUnion.mp hi
  obtain ⟨hp,hi⟩ := mem_iUnion.mp hp
  change completeCellIndex W i∈D
  rwa [completeCellIndex_actual W hi]

theorem completeCellIndex_preimage_cover (D : Set (ℕ×ℕ)) :
    completeCellIndex W ⁻¹' D ⊆ cellUnion W D ∪ {i | (i,0)∈D} := by
  intro i hi
  change completeCellIndex W i∈D at hi
  by_cases h : ∃ p : ℕ×ℕ,i∈(cellFor W p).sites W
  · rw [completeCellIndex,dite_eq_left h] at hi
    exact Or.inl (mem_iUnion.mpr ⟨h.choose,mem_iUnion.mpr ⟨hi,h.choose_spec⟩⟩)
  · rw [completeCellIndex,dite_eq_right h] at hi
    exact Or.inr hi

theorem completeCellIndex_RK (hA : ¬ Small I (⋃ n,A n)) :
    RKRowMap I (completeCellIndex W) := by
  intro D
  constructor
  · intro hD
    have hC := (cellUnion_exact W hA D).mp hD
    obtain ⟨n,hn⟩ := hD
    have hm : {i : ℕ | (i,0)∈D}.Finite :=
      (Set.finite_Iio n).subset fun i hi=>hn (i,0) hi
    exact I.mono _ _ (completeCellIndex_preimage_cover W D) (I.union _ _ hC (I.finite _ hm))
  · intro h
    exact (cellUnion_exact W hA D).mpr (I.mono _ _ (cellUnion_sub_preimage W D) h)

theorem small_union_or_rk (I : BorelNatIdeal)
    (A : ℕ→Set Cantor) (hA : ∀ n,Small I (A n)) :
    Small I (⋃ n,A n) ∨ ∃ r : ℕ→ℕ×ℕ,RKRowMap I r ∧ ∀ p, (r ⁻¹' {p}).Finite := by
  by_cases h : Small I (⋃ n,A n)
  · exact Or.inl h
  · let W := fun n=>(smallWitness_exists I (hA n)).some
    exact Or.inr ⟨completeCellIndex W,completeCellIndex_RK W h,completeCellIndex_finite W⟩

def PIdeal (I : BorelNatIdeal) : Prop :=
  ∀ S : ℕ→Set ℕ,(∀ n,I.small (S n)) → ∃ T : Set ℕ,I.small T ∧ ∀ n,(S n\T).Finite

theorem rkRowMap_not_pIdeal (I : BorelNatIdeal) {r : ℕ→ℕ×ℕ} (hr : RKRowMap I r) :
    ¬ PIdeal I := by
  intro hP
  let S (n : ℕ) := r ⁻¹' {p : ℕ×ℕ | p.1=n}
  have hs (n : ℕ) : I.small (S n) :=
    (hr _).mp ⟨n+1,fun p hp=>(show p.1=n from hp).symm ▸ Nat.lt_succ_self n⟩
  obtain ⟨T,hT,hrest⟩ := hP S hs
  have exists_col (n : ℕ) : ∃ m : ℕ, ∀ i : ℕ,r i=(n,m) → i∈T := by
    let bad := (fun i : ℕ=>(r i).2) '' (S n\T)
    have hBad : bad.Finite := (hrest n).image _
    obtain ⟨k,hk⟩ := hBad.bddAbove
    refine ⟨k+1,fun i hi=>?_⟩
    by_contra h
    have hb : k+1∈bad := ⟨i,⟨congrArg Prod.fst hi,h⟩,congrArg Prod.snd hi⟩
    exact Nat.not_succ_le_self _ (hk hb)
  choose m hm using exists_col
  let D : Set (ℕ×ℕ) := range (fun n : ℕ=>(n,m n))
  have hDT : r ⁻¹' D⊆T := by
    intro i hi
    obtain ⟨n,hn⟩ := hi
    exact hm n i hn.symm
  obtain ⟨n,hn⟩ := (hr D).mpr (I.mono _ _ hDT hT)
  exact Nat.lt_irrefl n (hn (n,m n) (mem_range_self n))

theorem small_iUnion_of_pIdeal (I : BorelNatIdeal) (hI : PIdeal I) (A : ℕ→Set Cantor)
    (hA : ∀ n,Small I (A n)) : Small I (⋃ n,A n) := by
  rcases small_union_or_rk I A hA with hs | ⟨r,hr,_⟩
  · exact hs
  · exact (rkRowMap_not_pIdeal I hr hI).elim

end
end InvariantsUniversality.MarkedFreeze.Solecki

#print axioms InvariantsUniversality.MarkedFreeze.Solecki.small_union_or_rk
#print axioms InvariantsUniversality.MarkedFreeze.Solecki.rkRowMap_not_pIdeal
