import IU254ActivePatches

open Set Function MeasureTheory TopologicalSpace

namespace InvariantsUniversality.LeastSupports.IdealField

variable {X Y D ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- Both patches use the same base ideal. The parameter map sends
each shift to the corresponding translated column parameters. -/
def badPair (J : X → Set (Set Y)) (x : X) (W : Set ((X × Y) × Witness))
    (cols : D → ι → X) (S : Fin n → Finset ι) (U : Fin n → Set Y)
    (p : Fin n → ι → Word) (a : Ordinal.{0}) (g : (ℕ → Bool) → D) (j : Fin n) :
    Set ((ℕ → Bool) × (ℕ → Bool)) :=
  {q | patch W cols S U p a j (g q.1) ∩ patch W cols S U p a j (g q.2) ∈ J x}

/-- The color j records a failure at j and success at every earlier
index. No color is assigned to pairs passing all tests. -/
def firstFailure (J : X → Set (Set Y)) (x : X) (W : Set ((X × Y) × Witness))
    (cols : D → ι → X) (S : Fin n → Finset ι) (U : Fin n → Set Y)
    (p : Fin n → ι → Word) (a : Ordinal.{0}) (g : (ℕ → Bool) → D) (j : Fin n) :
    Set ((ℕ → Bool) × (ℕ → Bool)) :=
  badPair J x W cols S U p a g j ∩
    ⋂ i : {i : Fin n // i < j}, (badPair J x W cols S U p a g i.val)ᶜ

variable {J : X → Set (Set Y)} {x : X} {W : Set ((X × Y) × Witness)}
    {cols : D → ι → X} {S : Fin n → Finset ι} {U : Fin n → Set Y}
    {p : Fin n → ι → Word} {a : Ordinal.{0}} {g : (ℕ → Bool) → D}

section Borel

variable [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace D]

theorem measurableSet_badPair (hB : BorelPositivity.{0} J) (x : X)
    (W : Set ((X × Y) × Witness)) (S : Fin n → Finset ι) (p : Fin n → ι → Word)
    (hcols : ∀ i, Measurable (fun d => cols d i)) (hU : ∀ j, MeasurableSet (U j))
    (a : Ordinal.{0}) (ha : (Iio a).Countable) (hg : Measurable g) (j : Fin n) :
    MeasurableSet (badPair J x W cols S U p a g j) := by
  let B := (ℕ → Bool) × (ℕ → Bool)
  let A : Set (X × B × Y) :=
    {q | q.2.2 ∈ patch W cols S U p a j (g q.2.1.1) ∩ patch W cols S U p a j (g q.2.1.2)}
  have hG := measurableSet_patch_graph W S p hcols hU a ha j
  have hA : MeasurableSet A := by
    have h₁ : Measurable (fun q : X × B × Y => (g q.2.1.1,q.2.2)) :=
      (hg.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd)
    have h₂ : Measurable (fun q : X × B × Y => (g q.2.1.2,q.2.2)) :=
      (hg.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd)
    exact (hG.preimage h₁).inter (hG.preimage h₂)
  have hbase : Measurable (fun q : B => (x,q)) := measurable_const.prodMk measurable_id
  exact MeasurableSet.of_compl ((hB B A hA).preimage hbase)

theorem measurableSet_firstFailure (hB : BorelPositivity.{0} J) (x : X)
    (W : Set ((X × Y) × Witness)) (S : Fin n → Finset ι) (p : Fin n → ι → Word)
    (hcols : ∀ i, Measurable (fun d => cols d i)) (hU : ∀ j, MeasurableSet (U j))
    (a : Ordinal.{0}) (ha : (Iio a).Countable) (hg : Measurable g) (j : Fin n) :
    MeasurableSet (firstFailure J x W cols S U p a g j) := by
  have h := measurableSet_badPair hB x W S p hcols hU a ha hg
  exact (h j).inter (MeasurableSet.iInter fun i => (h i.val).compl)

end Borel

theorem badPair_symm (j : Fin n) (t u : ℕ → Bool) :
    (t,u) ∈ badPair J x W cols S U p a g j ↔ (u,t) ∈ badPair J x W cols S U p a g j := by
  simp only [badPair,mem_ofPred_eq]
  rw [inter_comm]

theorem mem_firstFailure {q : (ℕ → Bool) × (ℕ → Bool)} {j : Fin n} :
    q ∈ firstFailure J x W cols S U p a g j ↔
      q ∈ badPair J x W cols S U p a g j ∧ ∀ i < j, q ∉ badPair J x W cols S U p a g i := by
  exact ⟨fun h => ⟨h.1,fun i hi => mem_iInter.1 h.2 ⟨i,hi⟩⟩,
    fun h => ⟨h.1,mem_iInter.2 fun i => h.2 i.val i.property⟩⟩

theorem firstFailure_symm (j : Fin n) (t u : ℕ → Bool) :
    (t,u) ∈ firstFailure J x W cols S U p a g j ↔
      (u,t) ∈ firstFailure J x W cols S U p a g j := by
  rw [mem_firstFailure,mem_firstFailure]
  simp only [badPair_symm (t := t) (u := u)]

theorem firstFailure_unique {q : (ℕ → Bool) × (ℕ → Bool)} {i j : Fin n}
    (hi : q ∈ firstFailure J x W cols S U p a g i)
    (hj : q ∈ firstFailure J x W cols S U p a g j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((mem_firstFailure.1 hj).2 i h hi.1).elim
  · exact h
  · exact ((mem_firstFailure.1 hi).2 j h hj.1).elim

theorem exists_firstFailure {q : (ℕ → Bool) × (ℕ → Bool)}
    (h : ∃ j, q ∈ badPair J x W cols S U p a g j) :
    ∃! j, q ∈ firstFailure J x W cols S U p a g j := by
  obtain ⟨j,hj,hmin⟩ := wellFounded_lt.has_min {j | q ∈ badPair J x W cols S U p a g j} h
  have hf : q ∈ firstFailure J x W cols S U p a g j :=
    mem_firstFailure.2 ⟨hj,fun i hi hbad => hmin i hbad hi⟩
  exact ⟨j,hf,fun _ h' => firstFailure_unique h' hf⟩

#print axioms measurableSet_badPair
#print axioms measurableSet_firstFailure
#print axioms badPair_symm
#print axioms firstFailure_symm
#print axioms firstFailure_unique
#print axioms exists_firstFailure

end InvariantsUniversality.LeastSupports.IdealField
