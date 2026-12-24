import IUMarkedExhaustionNormalizeStock

namespace InvariantsUniversality.MarkedFreeze.Submeasure
open Set Function Filter
open scoped Classical
noncomputable section

def SingletonTailSmall (M : ExhaustionMass) (S : Set ℕ) : Prop :=
  ∀ ε : ℝ,0<ε→{i | i∈S ∧ ε≤M.mass {i}}.Finite

theorem singletonTailSmall_of_exh (M : ExhaustionMass) {S : Set ℕ} (h : M.Exh S) :
    SingletonTailSmall M S := by
  intro ε hε
  obtain ⟨n,hn⟩ := h ε hε
  refine (finite_Iio n).subset fun i hi=>?_ 
  by_contra! h
  have hm := M.mono (show ({i} : Set ℕ) ⊆ S∩Ici n from
    singleton_subset_iff.mpr ⟨hi.1,Nat.le_of_not_gt h⟩)
  exact (not_lt_of_ge (hi.2.trans hm)) hn

theorem singletonLevelExists (M : ExhaustionMass) (i : ℕ) :
    ∃ n : ℕ,(1/2:ℝ)^n≤M.mass {i} := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (M.positive i) (show (1/2:ℝ)<1 by norm_num)
  exact ⟨n,hn.le⟩

def singletonLevel (M : ExhaustionMass) (i : ℕ) : ℕ := Nat.find (singletonLevelExists M i)

theorem singletonLevel_read (M : ExhaustionMass) (i : ℕ) :
    (1/2:ℝ)^(singletonLevel M i)≤M.mass {i} := Nat.find_spec (singletonLevelExists M i)

theorem singletonLevel_min (M : ExhaustionMass) (i n : ℕ)
    (h : (1/2:ℝ)^n≤M.mass {i}) : singletonLevel M i≤n :=
  Nat.find_min' (singletonLevelExists M i) h

theorem singletonTailSmall_iff_row_finite (M : ExhaustionMass) (S : Set ℕ) :
    SingletonTailSmall M S ↔ ∀ n,{i | i∈S ∧ singletonLevel M i=n}.Finite := by
  constructor
  · intro he n
    refine (he ((1/2:ℝ)^n) (by positivity)).subset fun i hi=>⟨hi.1,?_⟩
    exact hi.2 ▸ (singletonLevel_read M i)
  · intro h ε hε
    obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hε (show (1/2:ℝ)<1 by norm_num)
    let S₀ := ⋃ n∈Iic N,{i | i∈S ∧ singletonLevel M i=n}
    have hFin : S₀.Finite := (finite_Iic N).biUnion fun n _=>h n
    refine hFin.subset fun i hi=>?_ 
    have hn : singletonLevel M i≤N := singletonLevel_min M i N (hN.le.trans hi.2)
    exact mem_iUnion.mpr ⟨singletonLevel M i,mem_iUnion.mpr ⟨hn,hi.1,rfl⟩⟩

theorem exhaustion_mask_dichotomy (M : ExhaustionMass) :
    (∃ S,SingletonTailSmall M S ∧ ¬M.Exh S) ∨
      (∀ S,M.Exh S ↔ ∀ n,{i | i∈S ∧ singletonLevel M i=n}.Finite) := by
  by_cases h : ∃ S,SingletonTailSmall M S ∧ ¬M.Exh S
  · exact Or.inl h
  · exact Or.inr fun S=>
      ⟨fun he=>(singletonTailSmall_iff_row_finite M S).mp (singletonTailSmall_of_exh M he),
        fun hr=>by by_contra hh; exact h ⟨S,(singletonTailSmall_iff_row_finite M S).mpr hr,hh⟩⟩

end
end InvariantsUniversality.MarkedFreeze.Submeasure

#print axioms InvariantsUniversality.MarkedFreeze.Submeasure.exhaustion_mask_dichotomy
