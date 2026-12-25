import IU1853LocalIdeals

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation

universe u

variable {ι : Type} [Countable ι] {N : Type u} [Countable N] {I : PrintedIdeal N} {A : Set N}

/-- The bijection from the tagged sum to the partition preserves every
section. There is no bound on the number of occupied sections. -/
theorem goodOn_infinite_partition (S : ι → Set N) (hu : ⋃ i, S i = A)
    (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hgen : ∀ i, GeneratedClass (restricted I (S i)))
    (hcriterion : ∀ B ⊆ A, B ∈ I.carrier ↔ ∀ i, B ∩ S i ∈ I.carrier) :
    GoodOn I A := by
  subst A
  intro hInf
  obtain ⟨x,hx⟩ := hInf.nonempty
  obtain ⟨i,_⟩ := mem_iUnion.1 hx
  let _ : Nonempty ι := ⟨i⟩
  let e := Equiv.ofBijective _ (Set.sigmaToiUnion_bijective S hd)
  refine GeneratedClass.iso e ?_ (GeneratedClass.sum (fun j => restricted I (S j)) hgen)
  intro B
  have hSection (j : ι) :
      Subtype.val '' sumSection (e ⁻¹' B) j = (Subtype.val '' B) ∩ S j := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨e ⟨j,z⟩,hz,rfl⟩,z.property⟩
    · rintro ⟨⟨z,hz,rfl⟩,hzS⟩
      exact ⟨⟨z,hzS⟩,hz,rfl⟩
  change Subtype.val '' B ∈ I.carrier ↔ ∀ j, Subtype.val '' sumSection (e ⁻¹' B) j ∈ I.carrier
  rw [hcriterion _ Set.image_val_subset]
  exact forall_congr' fun j => by rw [hSection j]

/-- Group all finite pieces into a single remainder. If it is infinite,
its local ideal is the full power set. A finite remainder is absorbed. -/
theorem goodOn_partition (S : ι → Set N) (hu : ⋃ i, S i = A)
    (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hlocal : ∀ i, GoodOn I (S i))
    (hcriterion : ∀ B ⊆ A, B ∈ I.carrier ↔ ∀ i, B ∩ S i ∈ I.carrier) :
    GoodOn I A := by
  let J := {i : ι // (S i).Infinite}
  let T (i : J) := S i.val
  let W := ⋃ i, T i
  have hW : W ⊆ A := by
    rw [← hu]
    exact iUnion_subset (fun i => subset_iUnion S i.val)
  have hD : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    fun _ _ h => hd (fun e => h (Subtype.ext e))
  have hG (i : J) : GeneratedClass (restricted I (T i)) := hlocal i.val i.property
  have hRead (B : Set N) (hB : B ⊆ A) :
      B ∈ I.carrier ↔ ∀ i : J, B ∩ T i ∈ I.carrier := by
    rw [hcriterion B hB]
    refine ⟨fun h i => h i.val,?_⟩
    intro h i
    rcases (S i).finite_or_infinite with hf | hi
    · exact I.finite_mem (hf.subset inter_subset_right)
    · exact h ⟨i,hi⟩
  rcases (A \ W).finite_or_infinite with hf | hi
  · apply goodOn_of_finite_extension _ hW hf
    exact goodOn_infinite_partition T rfl hD hG (fun B hB => hRead B (hB.trans hW))
  · have hDis (i : J) : Disjoint (A \ W) (T i) :=
      Set.disjoint_of_subset_right (subset_iUnion T i) Set.disjoint_sdiff_left
    have hMem : A \ W ∈ I.carrier := by
      apply (hRead _ sdiff_subset).2
      intro i
      rw [(hDis i).inter_eq]
      exact I.finite_mem finite_empty
    let V (j : Option J) := j.elim (A \ W) T
    apply goodOn_infinite_partition V
    · rw [iUnion_option]
      exact sdiff_union_of_subset hW
    · intro i j hij
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact hDis _
      · exact (hDis _).symm
      · exact hD (fun e => hij (congrArg some e))
    · rintro (_ | i)
      · exact goodOn_of_mem hMem hi
      · exact hG i
    · intro B hB
      exact ⟨fun h _ => I.subset_mem inter_subset_left h,
        fun h => (hRead B hB).2 (fun i => h (some i))⟩

#print axioms goodOn_infinite_partition
#print axioms goodOn_partition

end InvariantsUniversality.Return.CountableSeparation
