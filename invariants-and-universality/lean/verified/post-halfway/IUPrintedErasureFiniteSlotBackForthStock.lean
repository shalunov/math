import PrintedAnchoredPlacement

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

structure PartialSlotMatching (E : ℕ→ℕ→Prop) where
  pairs : Finset (ℕ×ℕ)
  sound : ∀ p∈pairs,E p.1 p.2
  compatible : ∀ p∈pairs,∀ q∈pairs,p.1=q.1 ↔ p.2=q.2

namespace PartialSlotMatching
variable {E : ℕ→ℕ→Prop}

theorem fillLeft_exists (hInf : ∀ i, {j | E i j}.Infinite)
    (F : PartialSlotMatching E) (i : ℕ) :
    ∃ G : PartialSlotMatching E, F.pairs⊆G.pairs ∧ ∃ j,(i,j)∈G.pairs := by
  classical
  by_cases h : ∃ j,(i,j)∈F.pairs
  · exact ⟨F,fun _ h=>h,h⟩
  obtain ⟨j,hj,fresh⟩ := (hInf i).exists_notMem_finite
    (Finset.finite_toSet (F.pairs.image Prod.snd))
  let G : PartialSlotMatching E := {
    pairs := insert (i,j) F.pairs
    sound := fun p hp=>by
      rcases Finset.mem_insert.mp hp with rfl|hp
      · exact hj
      · exact F.sound p hp
    compatible := fun p hp q hq=>by
      rcases Finset.mem_insert.mp hp with rfl|hp
      · rcases Finset.mem_insert.mp hq with rfl|hq
        · simp
        · constructor
          · intro he
            have ep : q=(i,q.2) := Prod.ext he.symm rfl
            exact (h ⟨q.2,ep ▸ hq⟩).elim
          · intro he
            exact (fresh (Finset.mem_image.mpr ⟨q,hq,he.symm⟩)).elim
      · rcases Finset.mem_insert.mp hq with rfl|hq
        · constructor
          · intro he
            have eq : p=(i,p.2) := Prod.ext he rfl
            exact (h ⟨p.2,eq ▸ hp⟩).elim
          · intro he
            exact (fresh (Finset.mem_image.mpr ⟨p,hp,he⟩)).elim
        · exact F.compatible p hp q hq
  }
  exact ⟨G,Finset.subset_insert _ _,j,Finset.mem_insert_self _ _⟩

def swap (F : PartialSlotMatching E) : PartialSlotMatching (fun j i=>E i j) where
  pairs := F.pairs.image Prod.swap
  sound := fun p hp=>by
    obtain ⟨⟨i,j⟩,h,rfl⟩ := Finset.mem_image.mp hp
    exact F.sound (i,j) h
  compatible := fun p hp q hq=>by
    obtain ⟨⟨i,j⟩,h,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨i',j'⟩,h',rfl⟩ := Finset.mem_image.mp hq
    exact (F.compatible (i,j) h (i',j') h').symm

theorem mem_swap (F : PartialSlotMatching E) (i j : ℕ) :
    (j,i) ∈ F.swap.pairs ↔ (i,j)∈F.pairs := by
  change _∈F.pairs.image Prod.swap ↔ _
  constructor
  · intro h
    obtain ⟨⟨i',j'⟩,hp,he⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩ : j'=j ∧ i'=i := Prod.mk.inj he
    exact hp
  · exact fun h=>Finset.mem_image.mpr ⟨(i,j),h,rfl⟩

theorem fillRight_exists (hInf : ∀ j, {i | E i j}.Infinite)
    (F : PartialSlotMatching E) (j : ℕ) :
    ∃ G : PartialSlotMatching E, F.pairs⊆G.pairs ∧ ∃ i,(i,j)∈G.pairs := by
  obtain ⟨G,hG,i,hi⟩ := F.swap.fillLeft_exists hInf j
  refine ⟨G.swap,?_,i,(mem_swap G j i).mpr hi⟩
  rintro ⟨i,j⟩ h
  exact (mem_swap G j i).mpr (hG ((mem_swap F i j).mpr h))

def extendStage (hL : ∀ i,{j | E i j}.Infinite) (hR : ∀ j,{i | E i j}.Infinite)
    (F : PartialSlotMatching E) (n : ℕ) :
    {G : PartialSlotMatching E // F.pairs⊆G.pairs ∧ (∃ j,(n,j)∈G.pairs) ∧ (∃ i,(i,n)∈G.pairs)} := by
  let A := F.fillLeft_exists hL n
  let B := A.choose.fillRight_exists hR n
  exact ⟨B.choose,A.choose_spec.1.trans B.choose_spec.1,
    ⟨A.choose_spec.2.choose,B.choose_spec.1 A.choose_spec.2.choose_spec⟩,B.choose_spec.2⟩

def stage (hL : ∀ i,{j | E i j}.Infinite) (hR : ∀ j,{i | E i j}.Infinite)
    (F : PartialSlotMatching E) : ℕ→PartialSlotMatching E
  | 0=>F
  | n+1=>(extendStage hL hR (stage hL hR F n) n).1

theorem stage_mono (hL : ∀ i,{j | E i j}.Infinite) (hR : ∀ j,{i | E i j}.Infinite)
    (F : PartialSlotMatching E) :
    Monotone fun n=>(stage hL hR F n).pairs :=
  monotone_nat_of_le_succ fun n=>(extendStage hL hR (stage hL hR F n) n).2.1

/-- Any finite compatible matching of countably infinite occurrences
extends to one permutation respecting every extensional letter. -/
theorem extends_permutation (hL : ∀ i,{j | E i j}.Infinite) (hR : ∀ j,{i | E i j}.Infinite)
    (F : PartialSlotMatching E) :
    ∃ π : Equiv.Perm ℕ, (∀ i,E i (π i)) ∧ ∀ p∈F.pairs,π p.1=p.2 := by
  let S := stage hL hR F
  let A (i : ℕ) : ∃ j,(i,j)∈(S (i+1)).pairs := (extendStage hL hR (S i) i).2.2.1
  let B (j : ℕ) : ∃ i,(i,j)∈(S (j+1)).pairs := (extendStage hL hR (S j) j).2.2.2
  let f (i : ℕ) := (A i).choose
  have hf i : (i,f i)∈(S (i+1)).pairs := (A i).choose_spec
  have hm : Monotone (fun n=>(S n).pairs) := stage_mono hL hR F
  have related {n m i j i' j' : ℕ} (h : (i,j)∈(S n).pairs) (k : (i',j')∈(S m).pairs) :
      i=i' ↔ j=j' :=
    (S (max n m)).compatible _ (hm (le_max_left n m) h) _ (hm (le_max_right n m) k)
  have inj : Injective f := fun i i' h=>(related (hf i) (hf i')).mpr h
  have sur : Surjective f := by
    intro j
    obtain ⟨i,hi⟩ := B j
    exact ⟨i,(related (hf i) hi).mp rfl⟩
  refine ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun i=>(S (i+1)).sound _ (hf i),?_⟩
  rintro ⟨i,j⟩ h
  exact (related (hf i) (show (i,j)∈(S 0).pairs from h)).mp rfl

end PartialSlotMatching
end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.PartialSlotMatching.extends_permutation
