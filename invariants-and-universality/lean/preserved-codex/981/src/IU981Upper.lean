import IU981Large
import IU981Digits

/-! Theorem 9.8.1. Membership in the raw code set is a projection
of a coanalytic relation. The input pair consists of raw Borel codes
for the equivalence relation and the globally Gδ field. -/

namespace InvariantsUniversality.DoubleLarge
open Set MeasureTheory
open CompactIncompatibility.TreeLower CompactRandomChoice
open scoped Classical

abbrev WellFormed := WellFormedPair gateTag gateTag gateBase gateBase
noncomputable abbrev equivOf := actualPairSetoid gateTag gateTag gateBase gateBase
abbrev setOfCode := actualPairField gateTag gateBase

def Admissible (μ : ProbabilityMeasure B) (c : PairCode) : Prop :=
  c ∈ WellFormed ∧ IsGδ (setOfCode c) ∧ Large μ (setOfCode c)

def choiceCodes (μ : ProbabilityMeasure B) : Set PairCode :=
  {c | Admissible μ c ∧ HasInvariantStrictChoice (equivOf c) (setOfCode c)}

def someLawCodes : Set PairCode :=
  {c | ∃ μ : ProbabilityMeasure B, c ∈ choiceCodes μ}

def namedLawCodes (L : B → ProbabilityMeasure B) : Set (PairCode × B) :=
  {p | p.1 ∈ choiceCodes (L p.2)}

def Agrees (c : PairCode) (g : Layers) : Prop :=
  ∀ z : B × B, ¬ ((Signed gateTag gateBase true c.2 z ∧ z ∉ field g) ∨
    (Signed gateTag gateBase false c.2 z ∧ z ∈ field g))

theorem agrees_iff {c : PairCode} (hc : c ∈ WellFormed) (g : Layers) :
    Agrees c g ↔ field g = setOfCode c := by
  have hn (z : B × B) : Signed gateTag gateBase false c.2 z ↔ z ∉ setOfCode c :=
    (truthNegative_iff gateBase hc.choose_spec.choose z).trans
      (not_congr (truthPositive_iff gateBase hc.choose_spec.choose z).symm)
  unfold Agrees
  constructor
  · intro h
    ext z
    constructor
    · intro hz
      by_contra he
      exact h z (Or.inr ⟨(hn z).mpr he,hz⟩)
    · intro hz
      by_contra he
      exact h z (Or.inl ⟨hz,he⟩)
  · intro he z
    rw [he,hn]
    rintro (⟨hy,hn'⟩|⟨hn',hy⟩)
    · exact hn' hy
    · exact hn' hy

theorem wellFormed_ca : AnalyticSet WellFormedᶜ :=
  malformed_pair_analytic gateTag gateTag gateBase gateBase
    (completeBase_borel wideFieldBasic_borel) (completeBase_borel wideFieldBasic_borel)

theorem agrees_ca : CA (fun p : PairCode × Layers => Agrees p.1 p.2) := by
  let X := (PairCode × Layers) × (B × B)
  have : PolishSpace X := by constructor
  have ht (b : Bool) : AN (fun p : X => Signed gateTag gateBase b p.1.1.2 p.2) :=
    signed_test_analytic continuous_fst.fst.snd continuous_snd gateTag gateBase
      (completeBase_borel wideFieldBasic_borel) b
  have hg : IsGδ {p : X | p.2 ∈ field p.1.2} := by
    rw [show {p : X | p.2 ∈ field p.1.2} =
      ⋂ n, {p : X | p.2 ∈ layer p.1.2 n} by ext; simp [field]]
    exact IsGδ.iInter_of_isOpen fun n =>
      (joint_layer n).preimage (continuous_fst.snd.prodMk continuous_snd)
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hm : MeasurableSet {p : X | p.2 ∈ field p.1.2} := hg.measurableSet
  exact ca_all (ca_not (an_or (an_and (ht true) hm.compl.analyticSet)
    (an_and (ht false) hm.analyticSet)))

def Witness (L : B → ProbabilityMeasure B) (c : PairCode) (a : B) (w : Layers × Digits) : Prop :=
  c ∈ WellFormed ∧ Agrees c w.1 ∧ Large (L a) (field w.1) ∧ Selects c w.2

theorem witness_iff (L : B → ProbabilityMeasure B) (c : PairCode) (a : B) :
    c ∈ choiceCodes (L a) ↔ ∃ w, Witness L c a w := by
  constructor
  · rintro ⟨⟨hc,hg,hl⟩,h⟩
    obtain ⟨g,he⟩ := has_layers hg
    obtain ⟨d,hd⟩ := (selects_iff c hc).mpr h
    exact ⟨(g,d),hc,(agrees_iff hc g).mpr he,he.symm ▸ hl,hd⟩
  · rintro ⟨⟨g,d⟩,hc,hg,hl,hd⟩
    have he : field g = setOfCode c := (agrees_iff hc g).mp hg
    exact ⟨⟨hc,he ▸ field_gdelta g,he ▸ hl⟩,(selects_iff c hc).mp ⟨d,hd⟩⟩

set_option maxHeartbeats 1000000 in
theorem witness_ca {X : Type} [TopologicalSpace X] [PolishSpace X]
    {L : B → ProbabilityMeasure B} (hL : NamesLaws L)
    {c : X → PairCode} {a : X → B} {w : X → Layers × Digits}
    (hc : Continuous c) (ha : Continuous a) (hw : Continuous w) :
    CA (fun x => Witness L (c x) (a x) (w x)) := by
  unfold Witness
  refine ca_and (wellFormed_ca.preimage hc) (ca_and ?_ (ca_and ?_ ?_))
  · exact agrees_ca.preimage (hc.prodMk hw.fst)
  · exact (large_ca hL).preimage (ha.prodMk hw.fst)
  · exact selects_ca.preimage (hc.prodMk hw.snd)

theorem upper_named {L : B → ProbabilityMeasure B} (hL : NamesLaws L) :
    SigmaTwo (namedLawCodes L) := by
  have : PolishSpace (PairCode × B) := by constructor
  have : PolishSpace (Layers × Digits) := by constructor
  rw [show namedLawCodes L = {p : PairCode × B | ∃ w, Witness L p.1 p.2 w} by
    ext p; exact witness_iff L p.1 p.2]
  have : PolishSpace ((PairCode × B) × Layers × Digits) := by constructor
  exact sigma_project (witness_ca hL continuous_fst.fst continuous_fst.snd continuous_snd)

theorem upper_fixed (μ : ProbabilityMeasure B) : SigmaTwo (choiceCodes μ) := by
  obtain ⟨L,hL⟩ : ∃ L, NamesLaws L := lawNames
  obtain ⟨a,rfl⟩ := hL.1 μ
  have : PolishSpace (Layers × Digits) := by constructor
  rw [show choiceCodes (L a) = {c : PairCode | ∃ w, Witness L c a w} by
    ext c; exact witness_iff L c a]
  have : PolishSpace (PairCode × Layers × Digits) := by constructor
  exact sigma_project (witness_ca hL continuous_fst continuous_const continuous_snd)

theorem upper_variable : SigmaTwo someLawCodes := by
  obtain ⟨L,hL⟩ : ∃ L, NamesLaws L := lawNames
  have : PolishSpace (B × Layers × Digits) := by constructor
  have he : someLawCodes = {c : PairCode | ∃ v : B × Layers × Digits, Witness L c v.1 v.2} := by
    ext c
    constructor
    · rintro ⟨μ,h⟩
      obtain ⟨a,rfl⟩ := hL.1 μ
      obtain ⟨w,hw⟩ := (witness_iff L c a).mp h
      exact ⟨(a,w),hw⟩
    · rintro ⟨⟨a,w⟩,hw⟩
      exact ⟨L a,(witness_iff L c a).mpr ⟨w,hw⟩⟩
  rw [he]
  have : PolishSpace (PairCode × B × Layers × Digits) := by constructor
  exact sigma_project (witness_ca hL continuous_fst continuous_snd.fst continuous_snd.snd)

#print axioms upper_named
#print axioms upper_fixed
#print axioms upper_variable
end InvariantsUniversality.DoubleLarge
