import IU743RecursiveStages
import IU743HaarRank

/-! bridge.tex 564–584, second assertion of the original Corollary 7.4.3.
The first assertion is the frozen Haar threshold result.
All stages below arise from the original recursion on countable ordinals. -/

open Set Function Filter MeasureTheory Ordinal Order Topology TopologicalSpace
open InvariantsUniversality.PrimeChain
open InvariantsUniversality.Transport.JointOptimalLaws
open scoped Classical Topology

namespace InvariantsUniversality.PrimeExtension

noncomputable section

universe u v w

/-- A Borel reduction to an equivalence relation of the indicated
multiplicative rank. In a presentation of the target itself one
can use the identity reduction. -/
def potentialRankRead {Y : Type u} [MeasurableSpace Y] (H : Setoid Y) (r : Ordinal.{0}) : Prop :=
  ∃ X : Type v, ∃ t : TopologicalSpace X, ∃ m : MeasurableSpace X,
    letI := t
    letI := m
    SecondCountableTopology X ∧ BorelSpace X ∧
      ∃ R : X → X → Prop, Equivalence R ∧ PrimePi r {p : X × X | R p.1 p.2} ∧
        ∃ g : Y → X, Measurable g ∧ ∀ x y, H.r x y ↔ R (g x) (g y)

/-- The three alternatives are local to a control coordinate. The
predecessor and the rank presentation may vary independently. -/
def originalDiffuseControl (L : PrimeEquivalenceCodeBank) (a : CountableRank)
    {Y : Type u} [MeasurableSpace Y] (H : Setoid Y) : Prop :=
  (∃ b : CountableRank, b < a ∧ ∃ g : Y → Cantor, Measurable g ∧
    ∀ x y, H.r x y ↔ (actualPrimeStage L b).ideal.Rel (g x) (g y)) ∨
  potentialRankRead.{u,v} H (nextCountableRank a).val ∨
  (∃ g : Y → StructureTape, Measurable g ∧ ∀ x y, H.r x y ↔ structureIso (g x) (g y))

/-- At the chosen rank both resampling arguments apply to the same
reduction. Their typical representatives are selected separately. -/
theorem prime_rank_both_classes (s : PrimeStageData) {Y : Type u} [MeasurableSpace Y]
    {H : Setoid Y} (f : Cantor → Y) (mf : Measurable f)
    (respects : ∀ x y, s.ideal.Rel x y → H.r (f x) (f y))
    {X : Type v} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (R : X → X → Prop) (eR : Equivalence R)
    (hr : PrimePi s.rank.val {p : X × X | R p.1 p.2})
    (g : Y → X) (mg : Measurable g) (red : ∀ x y, H.r x y ↔ R (g x) (g y)) :
    bothFixedClasses H.r f := by
  have h (x y : Cantor) (p : s.ideal.Rel x y) : R ((g ∘ f) x) ((g ∘ f) y) :=
    (red _ _).mp (respects x y p)
  have mb (z : Cantor) : MeasurableSet {x | H.r (f x) (f z)} :=
    (class_borel_from_borel_graph_reduction mg hr.measurableSet red (f z)).preimage mf
  constructor
  · obtain ⟨u,hu⟩ := primeCompose_Haar_constancy (F := R) (J := s.J)
      hr eR (mg.comp mf) s.outer h
    obtain ⟨z,hz⟩ := hu.exists
    exact ⟨z,mb z,hu.mono fun _ hx => (red _ _).mpr (eR.trans hx (eR.symm hz))⟩
  · obtain ⟨u,hu⟩ := primeCompose_category_constancy (F := R) (J := s.J)
      hr eR (mg.comp mf) s.outer h
    obtain ⟨z,hz⟩ := (dense_of_mem_residual hu).nonempty
    exact ⟨z,mb z,hu.mono fun _ hx => (red _ _).mpr (eR.trans hx (eR.symm hz))⟩

variable {ι : Type w} {Y : ι → Type u} [∀ i, MeasurableSpace (Y i)] {H : ∀ i, Setoid (Y i)}

theorem original_stage_both_classes (L : PrimeEquivalenceCodeBank) (a : CountableRank)
    (f : Observation Y H (actualPrimeStage L a).control) (i : ι)
    (h : originalDiffuseControl.{u,v} L a (H i)) :
    bothFixedClasses (H i).r (f.eval i) := by
  have spec := actualPrimeStage_spec L a
  rcases h with ⟨b,hb,g,mg,hg⟩|⟨X,t,m,c,bor,R,eR,rank,g,mg,hg⟩|⟨g,mg,hg⟩
  · obtain ⟨p,mp,hp⟩ := actualStageSum_predecessor L hb
    obtain ⟨t,pol,bor,rank⟩ := spec.2.1
    exact prime_rank_both_classes (actualPrimeStage L a) (H := H i) (f.eval i) (f.b i)
      (f.respects i) (actualStageSum L a) (stageSum_equiv L a _) rank
      (p ∘ g) (mp.comp mg) (fun x y => (hg x y).trans (hp _ _))
  · exact prime_rank_both_classes (actualPrimeStage L a) (H := H i) (f.eval i) (f.b i)
      (f.respects i) R eR (rank.mono spec.1) g mg hg
  · exact native_prime_both_classes f (actualPrimeStage L a).ifin (actualPrimeStage L a).jfin
      i g mg hg

/-- Every family of the original experiments on the recursive Dα has
one fixed tuple on a common Borel conull set and another on a common
Borel comeager set. The continuous injective copy lies inside the
fixed-laws set itself. No typicality, reduction of predecessors into
the stage sum, or optimizer existence premise is needed. -/
theorem printed_diffuse_marginals_on_recursive_stages_7_4_3 [Countable ι]
    (L : PrimeEquivalenceCodeBank) (a : CountableRank)
    (f : Observation Y H (actualPrimeStage L a).control)
    (E : ι → PrintedUniformExperiment Cantor (actualPrimeStage L a).control)
    (c : FibreControls Y H (actualPrimeStage L a).control f (fun i => (E i).toLocal))
    (h : ∀ i, originalDiffuseControl.{u,v} L a (H i)) :
    primeCommonFixedLaws E (ae JPCube.fairHaar) ∧ primeCommonFixedLaws E (residual Cantor) :=
  prime_both_laws_of_fixed_classes f E c (actualPrimeStage L a).jfin
    (fun i => original_stage_both_classes L a f i (h i))

/-- The same conclusion with the code bank fixed once for the entire
chain, including stage zero. -/
theorem printed_diffuse_marginals_on_Dalpha_7_4_3 [Countable ι] (a : CountableRank)
    (f : Observation Y H (originalStage a).control)
    (E : ι → PrintedUniformExperiment Cantor (originalStage a).control)
    (c : FibreControls Y H (originalStage a).control f (fun i => (E i).toLocal))
    (h : ∀ i, originalDiffuseControl.{u,v} (Classical.choice exists_primeEquivalenceCodeBank)
      a (H i)) :
    primeCommonFixedLaws E (ae JPCube.fairHaar) ∧ primeCommonFixedLaws E (residual Cantor) :=
  printed_diffuse_marginals_on_recursive_stages_7_4_3 _ a f E c h

end

#print axioms prime_rank_both_classes
#print axioms original_stage_both_classes
#print axioms printed_diffuse_marginals_on_recursive_stages_7_4_3
#print axioms printed_diffuse_marginals_on_Dalpha_7_4_3
end InvariantsUniversality.PrimeExtension
