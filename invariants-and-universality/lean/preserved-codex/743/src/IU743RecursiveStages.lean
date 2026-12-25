import IU743PrimeStageData
import IU743StageSum

/-! prime.tex, the original recursive stages of the cofinal chain.
The source is the public bounded cofinal source. The remaining
summands are exactly the earlier stages of this very recursion. -/

open Set Function Filter MeasureTheory Ordinal Order Topology TopologicalSpace
open InvariantsUniversality.PrimeChain
open scoped Classical Topology
namespace InvariantsUniversality.PrimeExtension

noncomputable section

variable (L : PrimeEquivalenceCodeBank)

def priorIndex (a : CountableRank) (b : Iio a.val) : CountableRank :=
  ⟨b.val,show b.val < (ω₁ : Ordinal.{0}) from lt_trans (show b.val < a.val from b.property) a.property⟩

private theorem extend_sum (a : CountableRank) (d : Iio a.val → PrimeStageData) :
    ∃ s : PrimeStageData, s.extendsAt a (stageSum L a (fun b => (d b).ideal)) :=
  PrimeStageData.exists_extension a _ (stageSum_borel L a _ fun b => (d b).borel)
    (stageSum_equiv L a _)

/-- Choose the extension of the actual sum at every countable stage. -/
def actualPrimeStage (a : CountableRank) : PrimeStageData :=
  Classical.choose (extend_sum L a fun b => actualPrimeStage (priorIndex a b))
termination_by a.val
decreasing_by all_goals exact b.property

def priorIdeals (a : CountableRank) (b : Iio a.val) : BitIdeal ℕ :=
  (actualPrimeStage L (priorIndex a b)).ideal

abbrev actualStageSum (a : CountableRank) := stageSum L a (priorIdeals L a)

theorem actualPrimeStage_spec (a : CountableRank) :
    (actualPrimeStage L a).extendsAt a (actualStageSum L a) := by
  rw [actualPrimeStage]
  exact Classical.choose_spec (extend_sum L a fun b => actualPrimeStage L (priorIndex a b))

/-- A predecessor reduces to the very rank presentation used at the
current stage. No reduction or rank is supplied by the caller. -/
theorem actualStageSum_predecessor {a b : CountableRank} (h : b < a) :
    ∃ f : Cantor → StageTape a, Measurable f ∧
      ∀ x y, (actualPrimeStage L b).ideal.Rel x y ↔ actualStageSum L a (f x) (f y) :=
  stageSum_predecessor L a (priorIdeals L a) ⟨b.val,h⟩

theorem actualPrimeStage_strict {a b : CountableRank} (h : b < a) :
    (∃ f : Cantor → Cantor, Measurable f ∧
      ∀ x y, (actualPrimeStage L b).ideal.Rel x y ↔ (actualPrimeStage L a).ideal.Rel (f x) (f y)) ∧
    ¬ ∃ f : Cantor → Cantor, Measurable f ∧
      ∀ x y, (actualPrimeStage L a).ideal.Rel x y ↔ (actualPrimeStage L b).ideal.Rel (f x) (f y) := by
  obtain ⟨p,mp,hp⟩ := actualStageSum_predecessor L h
  obtain ⟨_,⟨t,pol,bor,rank⟩,r,mr,hr⟩ := actualPrimeStage_spec L a
  constructor
  · exact ⟨r ∘ p,mr.comp mp,fun x y => (hp x y).trans (hr _ _)⟩
  · rintro ⟨f,mf,hf⟩
    exact (actualPrimeStage L a).no_reduction_at_stage_rank (stageSum_equiv L a _) rank
      ⟨p ∘ f,mp.comp mf,fun x y => (hf x y).trans (hp _ _)⟩

theorem actualPrimeStage_cofinal {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (E : X → X → Prop) (mE : MeasurableSet {p : X × X | E p.1 p.2}) (eE : Equivalence E) :
    ∃ a : CountableRank, ∃ f : X → Cantor, Measurable f ∧
      ∀ x y, E x y ↔ (actualPrimeStage L a).ideal.Rel (f x) (f y) := by
  obtain ⟨a,p,mp,hp⟩ := boundedSourceCodeRelation_cofinal L E mE eE
  obtain ⟨u,mu,hu⟩ := stageSum_source L a (priorIdeals L a)
  obtain ⟨r,mr,hr⟩ := (actualPrimeStage_spec L a).2.2
  exact ⟨a,r ∘ u ∘ p,mr.comp (mu.comp mp),fun x y =>
    (hp x y).symm.trans ((hu _ _).trans (hr _ _))⟩

/-- Choose a bank once for the full chain. -/
def originalStage (a : CountableRank) : PrimeStageData :=
  actualPrimeStage (Classical.choice exists_primeEquivalenceCodeBank) a

end

#print axioms actualPrimeStage_spec
#print axioms actualStageSum_predecessor
#print axioms actualPrimeStage_strict
#print axioms actualPrimeStage_cofinal
#print axioms originalStage
end InvariantsUniversality.PrimeExtension
