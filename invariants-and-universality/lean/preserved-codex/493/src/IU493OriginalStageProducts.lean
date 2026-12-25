import IU743OriginalDiffuseMarginals
import IU492Simultaneous

/-!
The product and restriction clauses of prime.tex, jp:jump, lines 151–158 and 187–193.
Every occurrence of the source relation uses the one recursion fixed by originalStage.
-/

open Set Function Filter MeasureTheory
open InvariantsUniversality.PrimeChain
open InvariantsUniversality.Transport.JointOptimalLaws

namespace InvariantsUniversality.PrimeExtension

noncomputable section
set_option autoImplicit false

universe u v w t

/-- The restriction has the actual subspace as its carrier. -/
abbrev originalRestriction493 (a : CountableRank) (A : Set Cantor) : Setoid A :=
  Setoid.comap (Subtype.val : A → Cantor) (originalStage a).control

/-- Two Borel reductions, with extra information on the forward embedding
and with the inclusion specified in the reverse direction. -/
def RetainsDegree493 (a : CountableRank) (A : Set Cantor) : Prop :=
  (∃ e : Cantor → A, Continuous e ∧ Injective e ∧ Measurable e ∧
    (∀ x y, changedColumns (e x).val (e y).val = changedColumns x y) ∧
    ∀ x y, (originalStage a).ideal.Rel x y ↔ (originalRestriction493 a A).r (e x) (e y)) ∧
  (∃ g : A → Cantor, g = Subtype.val ∧ Measurable g ∧
    ∀ x y, (originalRestriction493 a A).r x y ↔ (originalStage a).ideal.Rel (g x) (g y))

/-- The degree statement is independent of any target or observation. -/
theorem original_degree_retention493 (a : CountableRank) (A : Set Cantor)
    (mA : MeasurableSet A) (large : ¬ IsMeagre A ∨ 0 < JPCube.fairHaar A) :
    RetainsDegree493 a A := by
  let s := originalStage a
  obtain ⟨e, ce, ie, he, cols, red⟩ :=
    primeCompose_has_actual_column_copy s.I s.J mA large
  have into (x : Cantor) : e x ∈ A := he ⟨x, rfl⟩
  refine ⟨⟨fun x => ⟨e x, into x⟩, ce.subtype_mk into, ?_, ce.measurable.subtype_mk,
    cols, fun x y => (red x y).symm⟩, ⟨Subtype.val, rfl, measurable_subtype_coe, fun _ _ => Iff.rfl⟩⟩
  exact fun _ _ h => ie (congrArg Subtype.val h)

/-- Opposite constant tapes have full difference set, hence distinct classes. -/
theorem original_separated493 (a : CountableRank) :
    (fun _ : ℕ => false) ≠ (fun _ => true) ∧
    ¬ (originalStage a).ideal.Rel (fun _ => false) (fun _ => true) := by
  constructor
  · exact fun h => Bool.false_ne_true (congrFun h 0)
  · intro h
    apply (originalStage a).proper
    simpa [BitIdeal.Rel, bitsDiff] using h

section Products

variable {ι : Type w} {Y : ι → Type u}

/-- A single dependent product. Its relation is coordinatewise, including
the vacuous relation when the index type is empty. -/
def productSetoid493 (H : ∀ i, Setoid (Y i)) : Setoid (∀ i, Y i) where
  r x y := ∀ i, (H i).r (x i) (y i)
  iseqv := {
    refl := fun x i => (H i).refl (x i)
    symm := fun h i => (H i).symm (h i)
    trans := fun h k i => (H i).trans (h i) (k i)
  }

variable [∀ i, MeasurableSpace (Y i)]

/-- Exactly the original three alternatives, chosen independently for each i.
The predecessor bank is definitionally the one in originalStage. -/
def OriginalTargets493 (a : CountableRank) (H : ∀ i, Setoid (Y i)) : Prop :=
  ∀ i, originalDiffuseControl.{u,v} (Classical.choice exists_primeEquivalenceCodeBank) a (H i)

/-- Project one Borel homomorphism by the measurable coordinate evaluations. -/
def productObservation493 (a : CountableRank) (H : ∀ i, Setoid (Y i))
    (f : Cantor → ∀ i, Y i) (mf : Measurable f)
    (hom : ∀ x y, (originalStage a).ideal.Rel x y → (productSetoid493 H).r (f x) (f y)) :
    Observation Y H (originalStage a).control where
  eval i x := f x i
  b i := (measurable_pi_apply i).comp mf
  respects i x y h := hom x y h i

variable [Countable ι]

/-- A copy in a specified set, preserving the literal columns and both
directions of the original equivalence. -/
def OriginalCopy493 (a : CountableRank) (A : Set Cantor) (e : Cantor → Cantor) : Prop :=
  Continuous e ∧ Injective e ∧ range e ⊆ A ∧
  (∀ x y, changedColumns (e x) (e y) = changedColumns x y) ∧
  (∀ x y, (originalStage a).ideal.Rel (e x) (e y) ↔ (originalStage a).ideal.Rel x y)

/-- Separate fixed sections feed the matching reading of simultaneous_copy492.
Only one copy is selected, after the prescribed set has been specified. -/
theorem original_observations493 (a : CountableRank) (H : ∀ i, Setoid (Y i))
    (allowed : OriginalTargets493.{u,v,w} a H)
    (o : Observation Y H (originalStage a).control) :
    (∀ i, bothFixedClasses (H i).r (o.eval i)) ∧
    ∀ A : Set Cantor, MeasurableSet A → (¬ IsMeagre A ∨ 0 < JPCube.fairHaar A) →
      ∃ e, OriginalCopy493 a A e ∧ ∀ i x y, (H i).r (o.eval i (e x)) (o.eval i (e y)) := by
  have fixed (i : ι) : bothFixedClasses (H i).r (o.eval i) :=
    original_stage_both_classes (Classical.choice exists_primeEquivalenceCodeBank)
      a o i (allowed i)
  refine ⟨fixed, ?_⟩
  intro A mA large
  let s := originalStage a
  let P := fun e : Cantor → Cantor =>
    (∀ x y, changedColumns (e x) (e y) = changedColumns x y) ∧
    (∀ x y, s.ideal.Rel (e x) (e y) ↔ s.ideal.Rel x y)
  obtain ⟨e, ce, ie, he, pe, same⟩ :=
    simultaneous_copy492 JPCube.fairHaar P
      (fun _ mB hB => primeCompose_has_actual_column_copy s.I s.J mB hB)
      H o.eval fixed A mA large
  exact ⟨e, ⟨ce, ie, he, pe⟩, same⟩

omit [∀ i, MeasurableSpace (Y i)] in
/-- For each reading the intersection is itself the pullback of one whole
product class. Choose its representative from the intersection. -/
theorem product_fixed_classes493 (H : ∀ i, Setoid (Y i)) (f : Cantor → ∀ i, Y i)
    (fixed : ∀ i, bothFixedClasses (H i).r (fun x => f x i)) :
    bothFixedClasses (productSetoid493 H).r f := by
  have joinClasses (l : Filter Cantor) [CountableInterFilter l]
      (realized : ∀ B : Set Cantor, B ∈ l → B.Nonempty)
      (hl : ∀ i, fixedClassAt (H i).r (fun x => f x i) l) :
      fixedClassAt (productSetoid493 H).r f l := by
    unfold fixedClassAt at hl
    choose z mz hz using hl
    let B := ⋂ i, {x | (H i).r (f x i) (f (z i) i)}
    have mb : MeasurableSet B := MeasurableSet.iInter mz
    have bl : B ∈ l := countable_iInter_mem.mpr hz
    obtain ⟨p, hp⟩ := realized B bl
    have eq : {x | (productSetoid493 H).r (f x) (f p)} = B := by
      ext x
      constructor
      · intro hx
        exact mem_iInter.mpr fun i => (H i).trans (hx i) (mem_iInter.mp hp i)
      · intro hx i
        exact (H i).trans (mem_iInter.mp hx i) ((H i).symm (mem_iInter.mp hp i))
    refine ⟨p, ?_⟩
    rw [eq]
    exact ⟨mb, bl⟩
  exact ⟨joinClasses (ae JPCube.fairHaar) (fun _ h => Filter.nonempty_of_mem h)
      (fun i => (fixed i).1),
    joinClasses (residual Cantor) (fun _ h => (dense_of_mem_residual h).nonempty)
      (fun i => (fixed i).2)⟩

/-- The entire product is constant modulo its setoid on a degree-preserving
copy inside every prescribed large Borel set. -/
def ProductPrime493 (a : CountableRank) (H : ∀ i, Setoid (Y i)) : Prop :=
  ∀ f : Cantor → ∀ i, Y i, Measurable f →
    (∀ x y, (originalStage a).ideal.Rel x y → (productSetoid493 H).r (f x) (f y)) →
    (∀ i, bothFixedClasses (H i).r (fun x => f x i)) ∧
    bothFixedClasses (productSetoid493 H).r f ∧
    ∀ A : Set Cantor, MeasurableSet A → (¬ IsMeagre A ∨ 0 < JPCube.fairHaar A) →
      ∃ e, OriginalCopy493 a A e ∧ ∀ x y, (productSetoid493 H).r (f (e x)) (f (e y))

theorem original_product_primeness493 (a : CountableRank) (H : ∀ i, Setoid (Y i))
    (allowed : OriginalTargets493.{u,v,w} a H) : ProductPrime493 a H := by
  intro f mf hom
  obtain ⟨fixed, copies⟩ :=
    original_observations493 a H allowed (productObservation493 a H f mf hom)
  refine ⟨fixed, product_fixed_classes493 H f fixed, ?_⟩
  intro A mA large
  obtain ⟨e, copy, same⟩ := copies A mA large
  exact ⟨e, copy, fun x y i => same i x y⟩

/-- A reduction would identify the images of the two separated tapes on
the very same copy. Reflection through the reduction and the copy is impossible. -/
theorem original_no_product_reduction493 (a : CountableRank) (H : ∀ i, Setoid (Y i))
    (allowed : OriginalTargets493.{u,v,w} a H) :
    ¬ ∃ f : Cantor → ∀ i, Y i, Measurable f ∧
      ∀ x y, (originalStage a).ideal.Rel x y ↔ (productSetoid493 H).r (f x) (f y) := by
  rintro ⟨f, mf, red⟩
  obtain ⟨_, _, copies⟩ :=
    original_product_primeness493 a H allowed f mf (fun x y => (red x y).mp)
  have pos : 0 < JPCube.fairHaar univ := by
    rw [measure_univ]
    exact zero_lt_one
  obtain ⟨e, ⟨_, _, _, _, reflect⟩, same⟩ := copies univ MeasurableSet.univ (.inr pos)
  let x : Cantor := fun _ => false
  let y : Cantor := fun _ => true
  exact (original_separated493 a).2 ((reflect x y).mp ((red (e x) (e y)).mpr (same x y)))

end Products

/-- Only the product and retention branch of the first paragraph of jp:jump.
The strict and cofinal clauses are specializations of the existing recursion.
All the remaining clauses refer to those very same originalStage ideals. -/
theorem printed_original_chain_products_retention_4_9_3 :
    (∀ a b : CountableRank, b < a →
      (∃ f : Cantor → Cantor, Measurable f ∧ ∀ x y,
        (originalStage b).ideal.Rel x y ↔ (originalStage a).ideal.Rel (f x) (f y)) ∧
      ¬ ∃ f : Cantor → Cantor, Measurable f ∧ ∀ x y,
        (originalStage a).ideal.Rel x y ↔ (originalStage b).ideal.Rel (f x) (f y)) ∧
    (∀ (X : Type t) [MeasurableSpace X] [StandardBorelSpace X] (E : X → X → Prop),
      MeasurableSet {p : X × X | E p.1 p.2} → Equivalence E →
      ∃ a : CountableRank, ∃ f : X → Cantor, Measurable f ∧
        ∀ x y, E x y ↔ (originalStage a).ideal.Rel (f x) (f y)) ∧
    ∀ a : CountableRank,
      (originalStage a).ideal.Borel ∧ (originalStage a).ideal.Proper ∧
      (∀ A : Set Cantor, MeasurableSet A → (¬ IsMeagre A ∨ 0 < JPCube.fairHaar A) →
        RetainsDegree493 a A) ∧
      ∀ (ι : Type w) [Countable ι] (Y : ι → Type u) [∀ i, MeasurableSpace (Y i)]
        (H : ∀ i, Setoid (Y i)), OriginalTargets493.{u,v,w} a H →
        ProductPrime493 a H ∧
        ¬ ∃ f : Cantor → ∀ i, Y i, Measurable f ∧
          ∀ x y, (originalStage a).ideal.Rel x y ↔ (productSetoid493 H).r (f x) (f y) := by
  refine ⟨fun _ _ h => actualPrimeStage_strict (Classical.choice exists_primeEquivalenceCodeBank) h,
    fun _ _ _ => actualPrimeStage_cofinal (Classical.choice exists_primeEquivalenceCodeBank), ?_⟩
  intro a
  refine ⟨(originalStage a).borel, (originalStage a).proper, original_degree_retention493 a, ?_⟩
  intro ι _ Y _ H allowed
  exact ⟨original_product_primeness493 a H allowed, original_no_product_reduction493 a H allowed⟩

end
end InvariantsUniversality.PrimeExtension
