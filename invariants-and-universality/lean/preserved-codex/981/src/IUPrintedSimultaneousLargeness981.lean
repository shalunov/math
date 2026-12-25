import IU981Reduction

/-! Invariants and Universality, Theorem 9.8.1 (printed pp. 150–151).
Complexity for simultaneous largeness. Source/InvariantChoice.tex 2353–2431.
The pair component codes the equivalence and field in the public Borel
grammar. HardOnGoodCodes keeps the first code and the probability fixed. -/

namespace InvariantsUniversality.DoubleLarge
open Set Function MeasureTheory
open CompactIncompatibility.TreeLower CompactRandomChoice

def SigmaTwoComplete {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  SigmaTwo A ∧ ∀ S : Set B, SigmaTwo S →
    ∃ f : B → X, Continuous f ∧ ∀ a, a ∈ S ↔ f a ∈ A

private theorem fixed_slice_upper (μ : ProbabilityMeasure B) (e : B) :
    SigmaTwo {r : B | (e,r) ∈ choiceCodes μ} := by
  obtain ⟨C,hC,h⟩ := upper_fixed μ
  let F (p : B × B) : PairCode × B := ((e,p.1),p.2)
  have hf : Continuous F := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  refine ⟨F ⁻¹' C,hC.preimage hf,?_⟩
  rw [h]
  ext r
  simp [F]

private theorem reads_choice {μ : ProbabilityMeasure B} {c : PairCode}
    (hc : Admissible μ c) (he : equivOf c = eventual) :
    (c ∈ choiceCodes μ ↔ HasInvariantStrictChoice eventual (setOfCode c)) ∧
    (c ∈ someLawCodes ↔ HasInvariantStrictChoice eventual (setOfCode c)) := by
  constructor
  · change Admissible μ c ∧ HasInvariantStrictChoice (equivOf c) (setOfCode c) ↔ _
    rw [he,and_iff_right hc]
  · constructor
    · rintro ⟨_,_,hs⟩
      rwa [← he]
    · intro hs
      exact ⟨μ,hc,he.symm ▸ hs⟩

/-- The complete raw-code result, including continuous promised-instance
hardness, both with a law in the input and with its name quantified out.
The fixed-relation slice alone is already complete. -/
theorem printed_theorem_9_8_1 :
    (∀ μ : ProbabilityMeasure B, SigmaTwo (choiceCodes μ)) ∧
    (∃ L, NamesLaws L) ∧
    ∃ (μ : ProbabilityMeasure B) (e : B),
      NullSingletonClass (μ : Measure B) ∧ Measure.IsOpenPosMeasure (μ : Measure B) ∧
      NamesTail e ∧ DJK.Hyperfinite eventual ∧
      MeasurableSet {p : B × B | eventual p.1 p.2} ∧
      (∀ x, {y | eventual x y}.Countable) ∧
      HardOnGoodCodes μ e ∧
      SigmaTwoComplete {r : B | (e,r) ∈ choiceCodes μ} ∧
      SigmaTwoComplete (choiceCodes μ) ∧
      SigmaTwoComplete someLawCodes ∧
      ∀ L, NamesLaws L → SigmaTwoComplete (namedLawCodes L) := by
  obtain ⟨μ,hat,hfull,hμ⟩ := fixedLaw
  obtain ⟨e,he⟩ := name_tail
  have hard := hard_on_good_codes he hμ
  have reduce (S : Set B) (hS : SigmaTwo S) :
      ∃ f : B → B, Continuous f ∧ ∀ a,
        (a ∈ S ↔ (e,f a) ∈ choiceCodes μ) ∧ (a ∈ S ↔ (e,f a) ∈ someLawCodes) := by
    obtain ⟨f,hf,h⟩ := hard S hS
    refine ⟨f,hf,fun a => ?_⟩
    obtain ⟨hc,hr,hs⟩ := h a
    obtain ⟨h₁,h₂⟩ := reads_choice hc hr
    exact ⟨hs.trans h₁.symm,hs.trans h₂.symm⟩
  refine ⟨upper_fixed,lawNames,μ,e,hat,hfull,he,eventual_hyperfinite,eventual_borel,
    eventual_countable,hard,⟨fixed_slice_upper μ e,?_⟩,⟨upper_fixed μ,?_⟩,
    ⟨upper_variable,?_⟩,?_⟩
  · intro S hS
    obtain ⟨f,hf,h⟩ := reduce S hS
    exact ⟨f,hf,fun a => (h a).1⟩
  · intro S hS
    obtain ⟨f,hf,h⟩ := reduce S hS
    exact ⟨fun a => (e,f a),continuous_const.prodMk hf,fun a => (h a).1⟩
  · intro S hS
    obtain ⟨f,hf,h⟩ := reduce S hS
    exact ⟨fun a => (e,f a),continuous_const.prodMk hf,fun a => (h a).2⟩
  · intro L hL
    refine ⟨upper_named hL,?_⟩
    obtain ⟨l,hl⟩ := hL.1 μ
    intro S hS
    obtain ⟨f,hf,h⟩ := reduce S hS
    refine ⟨fun a => ((e,f a),l),(continuous_const.prodMk hf).prodMk continuous_const,?_⟩
    intro a
    change a ∈ S ↔ (e,f a) ∈ choiceCodes (L l)
    rw [hl]
    exact (h a).1

#check printed_theorem_9_8_1
#print axioms printed_theorem_9_8_1

end InvariantsUniversality.DoubleLarge
