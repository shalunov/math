import IU493OriginalStageProducts
import IUPrimeChainDegreeJump493
import IUOriginalStageWadge493
import IUBorelWadge

open Set MeasureTheory
open InvariantsUniversality.Chapter1
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.PrimeChain
open InvariantsUniversality.Transport.JointOptimalLaws

namespace InvariantsUniversality.PrimeExtension

set_option autoImplicit false
universe u v w t z

/-- prime.tex, jp:jump. The degree operation and the Wadge graph use the
very same original stages as the restriction and product conclusions. -/
theorem printed_one_cofinal_chain_4_9_3 :
    ((∀ a b : CountableRank, b < a →
        Reduces (originalStage b).ideal.Rel (originalStage a).ideal.Rel ∧
        ¬ Reduces (originalStage a).ideal.Rel (originalStage b).ideal.Rel) ∧
      (∀ (X : Type t) [MeasurableSpace X] [StandardBorelSpace X] (E : X → X → Prop),
        MeasurableSet {p : X × X | E p.1 p.2} → Equivalence E →
        ∃ a : CountableRank, Reduces E (originalStage a).ideal.Rel) ∧
      ∀ a : CountableRank,
        (originalStage a).ideal.Borel ∧ (originalStage a).ideal.Proper ∧
        (∀ A : Set Cantor, MeasurableSet A → (¬ IsMeagre A ∨ 0 < JPCube.fairHaar A) →
          RetainsDegree493 a A) ∧
        ∀ (ι : Type w) [Countable ι] (Y : ι → Type u) [∀ i, MeasurableSpace (Y i)]
          (H : ∀ i, Setoid (Y i)), OriginalTargets493.{u,v,w} a H →
          ProductPrime493 a H ∧ ¬ Reduces (originalStage a).ideal.Rel (productSetoid493 H).r) ∧
    (∀ i j : CountableRank, i < j → Jump.PrimeTo (Jump.D j) (Jump.D i)) ∧
    (∀ (i : CountableRank) (Y : Type u) [MeasurableSpace Y] (H : Setoid Y),
      originalDiffuseControl.{u,v} (Classical.choice exists_primeEquivalenceCodeBank) i H →
      AllHomomorphismsForce (originalStage i).ideal.Rel H.r (originalStage i).ideal.Rel) ∧
    (∀ d : Jump.Degree, IsLeast {i | d ≤ Jump.deg (Jump.D i)} (Jump.a d)) ∧
    ∀ η : CountableRank,
      Monotone (Jump.jump η) ∧ (∀ d, d < Jump.jump η d) ∧
      (∀ (E : Jump.ER.{t}) (F : Jump.ER.{z}),
        Jump.deg F = Jump.jump η (Jump.deg E) → Jump.PrimeTo F E) ∧
      (∀ E : Jump.ER.{t}, Jump.PrimeTo (Jump.J η (Jump.deg E)) E) ∧
      ∀ d : Jump.Degree,
        Jump.J η d = Jump.D (Jump.index η d) ∧
        (Jump.J η d).r = (originalStage (Jump.index η d)).ideal.Rel ∧
        (Jump.index η d).val = max (Jump.a d).val η.val + 1 ∧
        η.val < (Jump.index η d).val + 1 ∧
        ∀ A : Set (ℕ → ℕ), 1 ≤ η.val → PrimePi η.val A →
          let G := {p : Cantor × Cantor | (Jump.J η d).r p.1 p.2}
          (∃ f : (ℕ → ℕ) → Cantor × Cantor, Continuous f ∧ A = f ⁻¹' G) ∧
          ¬ ∃ g : Cantor × Cantor → (ℕ → ℕ), Continuous g ∧ G = g ⁻¹' A := by
  refine ⟨printed_original_chain_products_retention_4_9_3,
    fun _ _ h => Jump.predecessor h, ?_, Jump.least, ?_⟩
  · intro i Y _ H allowed f hf
    let o : Observation (fun _ : Unit => Y) (fun _ => H) (originalStage i).control :=
      ⟨fun _ => f, fun _ => hf.1, fun _ => hf.2⟩
    have pos : 0 < JPCube.fairHaar univ := by
      rw [measure_univ]
      exact zero_lt_one
    obtain ⟨e, ⟨ce, _, _, _, red⟩, same⟩ :=
      (original_observations493 i (fun _ : Unit => H) (fun _ => allowed) o).2
        univ MeasurableSet.univ (.inr pos)
    let x : Cantor := fun _ => false
    exact ⟨e x, fun y => ⟨e y, same () x y⟩, ce.measurable.subtype_mk,
      fun y z => (red y z).symm⟩
  · intro η
    obtain ⟨mono, strict, prime⟩ := Jump.receiver.{t,z} η
    refine ⟨mono, strict, prime, Jump.prime η, ?_⟩
    intro d
    have step (b : Ordinal.{0}) : b < b + 1 := by
      rw [← Order.succ_eq_add_one]
      exact Order.lt_succ b
    have hi : η.val < (Jump.index η d).val + 1 := by
      rw [Jump.index_val]
      exact lt_of_le_of_lt (le_max_right (Jump.a d).val η.val) ((step _).trans (step _))
    refine ⟨rfl, rfl, Jump.index_val η d, hi, ?_⟩
    intro A hη hA
    exact originalStage_strictWadge BorelWadge.comparison (Jump.index η d) hη hi hA

end InvariantsUniversality.PrimeExtension
