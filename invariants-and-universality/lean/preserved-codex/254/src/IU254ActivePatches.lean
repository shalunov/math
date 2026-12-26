import IU254RankDescent

open Set Function Filter TopologicalSpace MeasureTheory
open scoped Topology

namespace InvariantsUniversality.LeastSupports.IdealField

universe v

/-- Downward closure and closure under countable unions for the ideal
at each base point. -/
structure SigmaIdealField {X Y : Type*} (J : X → Set (Set Y)) : Prop where
  empty : ∀ x, ∅ ∈ J x
  down : ∀ x, ∀ {A B : Set Y}, A ⊆ B → B ∈ J x → A ∈ J x
  unions : ∀ x, ∀ A : ℕ → Set Y, (∀ n, A n ∈ J x) → (⋃ n, A n) ∈ J x

/-- The parameterized Borel positivity assumption of ls:idealfield. -/
def BorelPositivity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (J : X → Set (Set Y)) : Prop :=
  ∀ (D : Type v) [MeasurableSpace D] [StandardBorelSpace D],
    ∀ A : Set (X × D × Y), MeasurableSet A →
      MeasurableSet {q : X × D | {y : Y | (q.1,q.2,y) ∈ A} ∉ J q.1}

variable {X Y ι κ : Type*} {D : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y]

def patch (W : Set ((X × Y) × Witness)) (cols : D → ι → X)
    (S : κ → Finset ι) (U : κ → Set Y) (p : κ → ι → Word) (a : Ordinal.{0})
    (j : κ) (d : D) : Set Y :=
  {y | y ∈ U j ∧ ∀ i ∈ S j, (cols d i,y) ∈ stage W a (p j i)}

def patchTest (J : X → Set (Set Y)) (base : D → X) (W : Set ((X × Y) × Witness))
    (cols : D → ι → X) (S : κ → Finset ι) (U : κ → Set Y) (p : κ → ι → Word)
    (a : Ordinal.{0}) : Set D :=
  {d | ∀ j, patch W cols S U p a j d ∉ J (base d)}

variable {J : X → Set (Set Y)} {base : D → X} {W : Set ((X × Y) × Witness)}
  {cols : D → ι → X} {S : κ → Finset ι} {U : κ → Set Y} {p : κ → ι → Word}

theorem patchTest_anti (hJ : SigmaIdealField J) (base : D → X) (W : Set ((X × Y) × Witness))
    (cols : D → ι → X) (S : κ → Finset ι) (U : κ → Set Y) (p : κ → ι → Word) :
    Antitone (patchTest J base W cols S U p) := by
  intro a b hab d hd j hsmall
  apply hd j
  apply hJ.down _ _ hsmall
  exact fun _ h => ⟨h.1,fun i hi => stage_anti W (p j i) hab (h.2 i hi)⟩

theorem initial_patch_positive (hJ : SigmaIdealField J)
    {R : Set (X × Y)} (hR : ∀ x, {y | (x,y) ∈ R} ∉ J x)
    (hW : projectionAt W emptyWord = R) (base : D → X) (a : Ordinal.{0}) :
    patchTest J base W (fun d (_ : Unit) => base d) (fun _ : Unit => {()})
      (fun _ => univ) (fun _ _ => emptyWord) a = univ := by
  apply Set.eq_univ_of_forall
  intro d j hs
  apply hR (base d)
  apply hJ.down _ _ hs
  intro y hy
  exact ⟨mem_univ _,fun _ _ => projectionAt_subset_stage W a _ (hW.symm ▸ hy)⟩

/-- Each participating column is duplicated at the two shifts, with
the same witness prefix. This reads exactly the intersection test. -/
theorem patch_double (W : Set ((X × Y) × Witness)) (cols : D → ι → X)
    (S : κ → Finset ι) (U : κ → Set Y) (p : κ → ι → Word)
    (a : Ordinal.{0}) (j : κ) (d e : D) :
    patch W (fun q : D × D => fun i : ι × Bool => cols (if i.2 then q.2 else q.1) i.1)
      (fun l => S l ×ˢ Finset.univ) U (fun l i => p l i.1) a j (d,e) =
      patch W cols S U p a j d ∩ patch W cols S U p a j e := by
  ext y
  constructor
  · intro h
    exact ⟨⟨h.1,fun i hi => h.2 (i,false) (Finset.mem_product.2 ⟨hi,Finset.mem_univ _⟩)⟩,
      ⟨h.1,fun i hi => h.2 (i,true) (Finset.mem_product.2 ⟨hi,Finset.mem_univ _⟩)⟩⟩
  · intro h
    refine ⟨h.1.1,?_⟩
    rintro ⟨i,b⟩ hi
    cases b
    · exact h.1.2 i (Finset.mem_product.1 hi).1
    · exact h.2.2 i (Finset.mem_product.1 hi).1

variable [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace D]

theorem measurableSet_patch_graph (W : Set ((X × Y) × Witness)) (S : κ → Finset ι)
    (p : κ → ι → Word) (hcols : ∀ i, Measurable (fun d => cols d i))
    (hU : ∀ j, MeasurableSet (U j)) (a : Ordinal.{0}) (ha : (Iio a).Countable) (j : κ) :
    MeasurableSet {q : D × Y | q.2 ∈ patch W cols S U p a j q.1} := by
  have e : {q : D × Y | q.2 ∈ patch W cols S U p a j q.1} =
      (Prod.snd ⁻¹' U j) ∩ ⋂ i ∈ S j,
        (fun q : D × Y => (cols q.1 i,q.2)) ⁻¹' stage W a (p j i) := by
    ext q
    simp only [patch, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
  rw [e]
  exact ((hU j).preimage measurable_snd).inter ((S j).measurableSet_biInter fun i _ =>
    (measurableSet_stage W a ha _).preimage (((hcols i).comp measurable_fst).prodMk measurable_snd))

theorem measurableSet_patchTest [Countable κ] [StandardBorelSpace D]
    (hB : BorelPositivity.{v} J) (hb : Measurable base) (W : Set ((X × Y) × Witness))
    (S : κ → Finset ι) (p : κ → ι → Word) (hcols : ∀ i, Measurable (fun d => cols d i))
    (hU : ∀ j, MeasurableSet (U j)) (a : Ordinal.{0}) (ha : (Iio a).Countable) :
    MeasurableSet (patchTest J base W cols S U p a) := by
  have e : patchTest J base W cols S U p a =
      ⋂ j, {d | patch W cols S U p a j d ∉ J (base d)} := by
    ext d
    simp only [patchTest,mem_ofPred_eq,mem_iInter]
  rw [e]
  apply MeasurableSet.iInter
  intro j
  have hG := measurableSet_patch_graph W S p hcols hU a ha j
  exact (hB D _ (hG.preimage measurable_snd)).preimage (hb.prodMk measurable_id)

#print axioms patchTest_anti
#print axioms initial_patch_positive
#print axioms patch_double
#print axioms measurableSet_patchTest

end InvariantsUniversality.LeastSupports.IdealField
