module
public import JaffePrescribed.Criterion

/-!
The probability-algebra criterion. Every event is taken in the same ambient
Borel space and then mapped to its class for the specified probability.
-/
public section
open MeasureTheory Set Filter
open InvariantsUniversality.Transport
open InvariantsUniversality.Transport.InvariantEntropy

namespace InvariantsUniversality.InvariantChoice.Jaffe.Prescribed

variable {X : Type*} [F : MeasurableSpace X] {R : X → X → Prop}

/-- The ambient probability algebra as the set of measurable event germs.
The filter quotient identifies predicates precisely up to almost sure equality. -/
@[expose] def probabilityAlgebra (P : ProbabilityMeasure X) :=
  {g : Germ (ae P.val) Prop // ∃ A : Set X, MeasurableSet A ∧ Germ.ofFun A = g}

@[expose] def eventClass (P : ProbabilityMeasure X) (A : Set X) (hA : MeasurableSet A) :
    probabilityAlgebra P := ⟨Germ.ofFun A, A, hA, rfl⟩

theorem eventClass_eq_iff {P : ProbabilityMeasure X} {A B : Set X}
    {hA : MeasurableSet A} {hB : MeasurableSet B} :
    eventClass P A hA = eventClass P B hB ↔ A =ᵐ[P.val] B :=
  Subtype.ext_iff.trans Germ.coe_eq

/-- The image of a subfield inside that single ambient probability algebra. -/
@[expose] def eventImage (P : ProbabilityMeasure X) (H : InvariantEntropy.Subfield F) :
    Set (probabilityAlgebra P) :=
  range (fun S : {A : Set X // @MeasurableSet X H.val A} =>
    eventClass P S.val (H.property _ S.property))

theorem eventImage_subset_iff (P : ProbabilityMeasure X) (G H : InvariantEntropy.Subfield F) :
    eventImage P G ⊆ eventImage P H ↔
      ∀ A : Set X, @MeasurableSet X G.val A →
        ∃ S : Set X, @MeasurableSet X H.val S ∧ A =ᵐ[P.val] S := by
  constructor
  · intro h A hA
    obtain ⟨⟨S,hS⟩,he⟩ := h (mem_range_self (⟨A,hA⟩ : {B : Set X // @MeasurableSet X G.val B}))
    exact ⟨S,hS,eventClass_eq_iff.mp he.symm⟩
  · rintro h _ ⟨⟨A,hA⟩,rfl⟩
    obtain ⟨S,hS,he⟩ := h A hA
    exact ⟨⟨S,hS⟩,eventClass_eq_iff.mpr he.symm⟩

theorem dirac_mem {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) {x : X}
    (h : A =ᵐ[Measure.dirac x] B) : x ∈ A ↔ x ∈ B := by
  have e := measure_congr h
  rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hB] at e
  by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [hx,hy] at e ⊢

/-- Testing the image inclusion under two-point laws recovers literal
invariance even though the image criterion itself is modulo null sets. -/
theorem pointwise_iff_images (H : InvariantEntropy.Subfield F) :
    H.val ≤ (invariants R).val ↔
      ∀ P : ProbabilityMeasure X, eventImage P H ⊆ eventImage P (invariants R) := by
  constructor
  · intro h P
    exact (eventImage_subset_iff _ _ _).mpr fun A hA => ⟨A,h _ hA,EventuallyEq.rfl⟩
  · intro h A hA
    have hB : MeasurableSet A := H.property _ hA
    refine mem_invariants.mpr ⟨hB,?_⟩
    intro x y hxy
    obtain ⟨S,hS,ex,ey⟩ := simultaneous_version (A := A) (invariants R)
      (fun P hp => (eventImage_subset_iff _ _ _).mp (h ⟨P,hp⟩) A hA)
      (Measure.dirac x) (Measure.dirac y)
    obtain ⟨hs,hi⟩ := mem_invariants.mp hS
    exact (dirac_mem hB hs ex).trans ((hi x y hxy).trans (dirac_mem hB hs ey).symm)

/-- Strong duality in Jaffe (1.4) is equivalent to equality of the two
images in the probability algebra for every ambient Borel probability. -/
theorem prescribed_iff_images [StandardBorelSpace X]
    (hm : MeasurableSet {z : X × X | R z.1 z.2}) (he : Equivalence R)
    (H : InvariantEntropy.Subfield F) :
    allPriorsOriginalJaffeStrongDual R H ↔
      ∀ P : ProbabilityMeasure X, eventImage P H = eventImage P (invariants R) := by
  rw [prescribed_iff hm he,pointwise_iff_images]
  constructor
  · rintro ⟨hle,hv⟩ P
    refine Subset.antisymm (hle P) ((eventImage_subset_iff _ _ _).mpr ?_)
    intro A hA
    obtain ⟨hB,hi⟩ := mem_invariants.mp hA
    exact @hv P.val P.property A hB hi
  · intro h
    refine ⟨fun P => (h P).subset,?_⟩
    intro P hp A hA hi
    exact (eventImage_subset_iff _ _ _).mp (h ⟨P,hp⟩).symm.subset A
      (mem_invariants.mpr ⟨hA,hi⟩)

end InvariantsUniversality.InvariantChoice.Jaffe.Prescribed
