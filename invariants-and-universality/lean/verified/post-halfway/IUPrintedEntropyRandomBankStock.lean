module
public import IUPrintedEntropyWordLowerStock
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal BigOperators
open MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X]

def mixtureIndexLaw (p : ℕ→ℝ≥0∞) : Measure ℕ :=
  Measure.sum (fun i => (p i) • Measure.dirac i)

def countableMixtureCoverage (p : ℕ→ℝ≥0∞) (J : ℕ→Set X) (x : X) : ℝ≥0∞ :=
  ∑' i, (J i).indicator (fun _ => p i) x

theorem mixtureIndexLaw_prob (p : ℕ→ℝ≥0∞) (hp : ∑' i, p i = 1) :
    IsProbabilityMeasure (mixtureIndexLaw p) := by
  refine ⟨?_⟩
  simpa only [mixtureIndexLaw,Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,
    Measure.dirac_apply',MeasurableSet.univ,Set.indicator_univ,Pi.one_apply,smul_eq_mul,mul_one] using hp

omit [MeasurableSpace X] in
theorem countableMixtureCoverage_read (p : ℕ→ℝ≥0∞) (J : ℕ→Set X) (x : X) :
    mixtureIndexLaw p {i | x ∈ J i} = countableMixtureCoverage p J x := by
  unfold mixtureIndexLaw countableMixtureCoverage
  rw [Measure.sum_apply_of_countable]
  congr 1
  funext i
  rw [Measure.smul_apply,Measure.dirac_apply,smul_eq_mul]
  by_cases h : x ∈ J i <;> simp [h]

theorem countableMixtureCoverage_measurable (p : ℕ→ℝ≥0∞) (J : ℕ→Set X)
    (hJ : ∀ i, MeasurableSet (J i)) : Measurable (countableMixtureCoverage p J) :=
  Measurable.tsum (fun i => measurable_const.indicator (hJ i))

def sampledWordHit {n : ℕ} (J : ℕ→Set X) (x : Fin n→X) : Set (Fin n→ℕ) :=
  coordinateWordBox (fun i => {j | x i ∈ J j})

omit [MeasurableSpace X] in
theorem sampledWordHit_probability (p : ℕ→ℝ≥0∞) (hp : ∑' i, p i=1) {n : ℕ} (J : ℕ→Set X) (x : Fin n→X) :
    fixedWordMeasure (mixtureIndexLaw p) n (sampledWordHit J x) =
      wordWeight (countableMixtureCoverage p J) x := by
  let _ := mixtureIndexLaw_prob p hp
  rw [fixedWordMeasure,sampledWordHit,coordinateWordBox,Measure.pi_pi]
  simp only [wordWeight,countableMixtureCoverage_read]

def sampledBankLaw (p : ℕ→ℝ≥0∞) (n k : ℕ) : Measure (Fin k→Fin n→ℕ) :=
  fixedWordMeasure (fixedWordMeasure (mixtureIndexLaw p) n) k

def sampledBankCover {n k : ℕ} (J : ℕ→Set X) (B : Fin k→Fin n→ℕ) : Set (Fin n→X) :=
  ⋃ j, coordinateWordBox (fun i => J (B j i))

def sampledBankMissEvent {n k : ℕ} (J : ℕ→Set X) :
    Set ((Fin k→Fin n→ℕ) × (Fin n→X)) :=
  {p | p.2 ∉ sampledBankCover J p.1}

theorem sampledBankCover_measurable {n k : ℕ} (J : ℕ→Set X) (hJ : ∀ i, MeasurableSet (J i))
    (B : Fin k→Fin n→ℕ) :
    MeasurableSet (sampledBankCover J B) := by
  unfold sampledBankCover coordinateWordBox
  exact MeasurableSet.iUnion fun j => MeasurableSet.univ_pi (fun i => hJ (B j i))

theorem sampledBankMissEvent_measurable {n k : ℕ} (J : ℕ→Set X)
    (hJ : ∀ i, MeasurableSet (J i)) : MeasurableSet (sampledBankMissEvent (n:=n) (k:=k) J) := by
  have he : sampledBankMissEvent (n:=n) (k:=k) J =
      ⋂ j : Fin k, (⋂ i : Fin n, ⋃ m : ℕ,
        {p : (Fin k→Fin n→ℕ) × (Fin n→X) | p.1 j i = m} ∩ {p | p.2 i ∈ J m})ᶜ := by
    ext x
    simp only [sampledBankMissEvent,mem_ofPred_eq,sampledBankCover,mem_iUnion,not_exists,
      mem_iInter,mem_compl_iff,mem_inter_iff,coordinateWordBox,mem_univ_pi]
    constructor
    · intro h j h'
      exact h j fun i => let ⟨m,hm,hm'⟩ := h' i; hm.symm ▸ hm'
    · intro h j h'
      exact h j fun i => ⟨x.1 j i,rfl,h' i⟩
  rw [he]
  refine MeasurableSet.iInter fun j => (MeasurableSet.iInter fun i =>
    MeasurableSet.iUnion fun m => MeasurableSet.inter ?_ ?_).compl
  · exact measurableSet_singleton m |>.preimage
      ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_fst))
  · exact (hJ m).preimage ((measurable_pi_apply i).comp measurable_snd)

omit [MeasurableSpace X] in
theorem sampledBank_missProbability (p : ℕ→ℝ≥0∞) (hp : ∑' i, p i = 1)
    {n k : ℕ} (J : ℕ→Set X) (x : Fin n→X) :
    sampledBankLaw p n k {B | x ∉ sampledBankCover J B} =
      (1-wordWeight (countableMixtureCoverage p J) x)^k := by
  let _ := mixtureIndexLaw_prob p hp
  let _ : IsProbabilityMeasure (fixedWordMeasure (mixtureIndexLaw p) n) := by
    unfold fixedWordMeasure
    infer_instance
  have he : {B : Fin k→Fin n→ℕ | x ∉ sampledBankCover J B} =
      Set.univ.pi (fun _ : Fin k => (sampledWordHit J x)ᶜ) := by
    ext B
    simp only [sampledBankCover,mem_ofPred_eq,mem_iUnion,not_exists,mem_univ_pi,
      mem_compl_iff,sampledWordHit,coordinateWordBox]
  have hm : MeasurableSet (sampledWordHit J x) := by
    unfold sampledWordHit coordinateWordBox
    exact MeasurableSet.univ_pi (fun _ => (Set.to_countable _).measurableSet)
  rw [he,sampledBankLaw]
  change Measure.pi (fun _ : Fin k => fixedWordMeasure (mixtureIndexLaw p) n)
    (Set.univ.pi (fun _ => (sampledWordHit J x)ᶜ)) = _
  rw [Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    measure_compl hm (measure_ne_top _ _),measure_univ,sampledWordHit_probability p hp]

/-- Expected uncovered mass of the literal k independently sampled allowed
boxes in the printed arg; this is a finite product identity at arbitrary X. -/
theorem expectedUncovered_sampledBank (π : Measure X) [IsProbabilityMeasure π]
    (p : ℕ→ℝ≥0∞) (hp : ∑' i,p i=1) (J : ℕ→Set X) (hJ : ∀ i, MeasurableSet (J i)) (n k : ℕ) :
    (∫⁻ B : Fin k→Fin n→ℕ,
      (fixedWordMeasure π n) (sampledBankCover J B)ᶜ ∂sampledBankLaw p n k) =
      ∫⁻ x : Fin n→X, (1-wordWeight (countableMixtureCoverage p J) x)^k ∂fixedWordMeasure π n := by
  let _ := mixtureIndexLaw_prob p hp
  let _ : IsProbabilityMeasure (fixedWordMeasure (mixtureIndexLaw p) n) := by
    unfold fixedWordMeasure
    infer_instance
  let _ : IsProbabilityMeasure (sampledBankLaw p n k) := by
    unfold sampledBankLaw fixedWordMeasure
    infer_instance
  let _ : IsProbabilityMeasure (fixedWordMeasure π n) := by
    unfold fixedWordMeasure
    infer_instance
  let S := sampledBankMissEvent (n:=n) (k:=k) J
  have hS := sampledBankMissEvent_measurable (n:=n) (k:=k) J hJ
  calc
    _ = ((sampledBankLaw p n k).prod (fixedWordMeasure π n)) S :=
      (Measure.prod_apply hS).symm
    _ = _ := by
      rw [Measure.prod_apply_symm hS]
      apply lintegral_congr
      intro x
      exact sampledBank_missProbability p hp J x

theorem exists_cover_of_expectedUncovered_lt (π : Measure X) [IsProbabilityMeasure π]
    (p : ℕ→ℝ≥0∞) (hp : ∑' i,p i=1) (J : ℕ→Set X) (hJ : ∀ i, MeasurableSet (J i)) (n k : ℕ)
    {η : ℝ≥0∞} (hη : η ≤ 1)
    (h : (∫⁻ x : Fin n→X, (1-wordWeight (countableMixtureCoverage p J) x)^k ∂fixedWordMeasure π n) < η) :
    ∃ B : Fin k→Fin n→ℕ, 1-η ≤ fixedWordMeasure π n (sampledBankCover J B) := by
  let _ := mixtureIndexLaw_prob p hp
  let _ : IsProbabilityMeasure (sampledBankLaw p n k) := by
    unfold sampledBankLaw fixedWordMeasure
    infer_instance
  let _ : IsProbabilityMeasure (fixedWordMeasure π n) := by
    unfold fixedWordMeasure
    infer_instance
  rw [← expectedUncovered_sampledBank π p hp J hJ n k] at h
  by_contra! hb
  have hc (B : Fin k→Fin n→ℕ) : η ≤ fixedWordMeasure π n (sampledBankCover J B)ᶜ := by
    rw [measure_compl (sampledBankCover_measurable J hJ B) (measure_ne_top _ _),measure_univ,
      ← ENNReal.sub_sub_cancel ENNReal.one_ne_top hη]
    exact tsub_le_tsub_left (hb B).le _
  have hh := lintegral_mono (μ:=sampledBankLaw p n k) hc
  rw [lintegral_const,measure_univ,mul_one] at hh
  exact (not_lt_of_ge hh) h

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.expectedUncovered_sampledBank
#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.exists_cover_of_expectedUncovered_lt
