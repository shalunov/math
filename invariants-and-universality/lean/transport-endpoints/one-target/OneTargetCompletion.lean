module
public import OneTarget
public import ConditionalRead

public section
open scoped Classical ENNReal Topology MeasureTheory
open MeasureTheory Set Filter Function Topology
open InvariantsUniversality.Transport.Quotas
open InvariantsUniversality.Transport.ConditionalRead

namespace InvariantsUniversality.Transport.OneTarget
variable {X U : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace U] [StandardBorelSpace U]

theorem hasReplaySampling_of_atomless (μ : ProbabilityMeasure X) (m : ProbabilityMeasure U)
    [NullSingletonClass (m : Measure U)] : HasReplaySampling μ m := by
  let : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  let : Nonempty U := nonempty_of_isProbabilityMeasure (m : Measure U)
  apply hasReplaySampling_intro μ m
  intro ν q
  obtain ⟨Q,hQ,hl⟩ := exists_standardBorel_replay_with q.measure (m : Measure U)
  have hf : q.measure.fst = (μ : Measure X) := by
    exact congrArg (fun p : ProbabilityMeasure X => (p : Measure X)) q.property.1
  refine ⟨Q,hQ,?_⟩
  rw [hf] at hl
  exact hl

theorem nonempty_replayPair_of_atomless (μ : ProbabilityMeasure X) (m : ProbabilityMeasure U)
    [NullSingletonClass (μ : Measure X)] : Nonempty (ReplayPair μ m) := by
  let : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  let : Nonempty U := nonempty_of_isProbabilityMeasure (m : Measure U)
  obtain ⟨V,hV,hv⟩ := exists_uniform_read (μ : Measure X)
  obtain ⟨F,hF,hf⟩ := exists_uniform_sample ((ProbabilityMeasure.prod μ m : ProbabilityMeasure (X × U)) : Measure (X × U))
  refine ⟨⟨F ∘ V,hF.comp hV,Subtype.ext ?_⟩⟩
  change (μ : Measure X).map (F ∘ V) = _
  rw [← Measure.map_map hF hV,hv,hf]
  rfl

/-- Clause (3) uses the concrete Borel conditional kernel of the actual law of
`(S x,x)`. It requires exact preservation of μ and almost sure forward order. -/
def HasDiffuseForward (μ : ProbabilityMeasure X) (R : Set (X × X)) : Prop :=
  letI : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  ∃ S : X → X, Measurable S ∧ μ.map S = μ ∧ (∀ᵐ x ∂(μ : Measure X), (x,S x) ∈ R) ∧
    ∀ᵐ s ∂(μ : Measure X), NullSingletonClass (conditionalStandard (observationLaw (μ : Measure X) S) s)

private theorem graphScore_one_iff_ae (μ : ProbabilityMeasure X) {R : Set (X × X)}
    (hR : AnalyticSet R) {S : X → X} (hS : Measurable S) :
    graphScore μ R S = 1 ↔ ∀ᵐ x ∂(μ : Measure X), (x,S x) ∈ R := by
  have h := graph_failure_eq_one_sub μ hR hS
  rw [ae_iff]
  constructor
  · intro hQ
    rw [hQ,sub_self] at h
    exact ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (measure_ne_top _ _)
  · intro hQ
    have hz : (μ : Measure X).real {x | (x,S x) ∉ R} = 0 := by simp [measureReal_def,hQ]
    linarith

theorem perfect_replay_iff_diffuseForward (μ : ProbabilityMeasure X) (m : ProbabilityMeasure U)
    [NullSingletonClass (m : Measure U)] {R : Set (X × X)} (hR : AnalyticSet R) :
    1 ∈ forwardScores μ m R ↔ HasDiffuseForward μ R := by
  let : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  let : Nonempty U := nonempty_of_isProbabilityMeasure (m : Measure U)
  constructor
  · rintro ⟨P,hP⟩
    let S := Prod.fst ∘ P.read
    let V := Prod.snd ∘ P.read
    have hS : Measurable S := measurable_fst.comp P.measurable_read
    have hV : Measurable V := measurable_snd.comp P.measurable_read
    have hf : μ.map S = μ := by
      apply Subtype.ext
      change (μ : Measure X).map S = (μ : Measure X)
      rw [← Measure.map_map measurable_fst P.measurable_read]
      change ((μ.map P.read : ProbabilityMeasure (X × U)) : Measure (X × U)).map Prod.fst = _
      rw [P.law]
      exact congrArg (fun p : ProbabilityMeasure X => (p : Measure X)) (ProbabilityMeasure.map_fst_prod μ m)
    refine ⟨S,hS,hf,(graphScore_one_iff_ae μ hR hS).mp hP,?_⟩
    have hfm : (μ : Measure X).map S = (μ : Measure X) :=
      congrArg (fun p : ProbabilityMeasure X => (p : Measure X)) hf
    have hprod : (μ : Measure X).map (fun x => (S x,V x)) = ((μ : Measure X).map S).prod m := by
      rw [hfm]
      have he : (fun x => (S x,V x)) = P.read := by funext x; exact Prod.eta _
      rw [he]
      exact congrArg (fun p : ProbabilityMeasure (X × U) => (p : Measure (X × U))) P.law
    simpa only [hfm] using
      (conditional_diffuse_iff_independent_with (μ : Measure X) hS (m : Measure U)).mpr ⟨V,hV,hprod⟩
  · rintro ⟨S,hS,hf,ha,hd⟩
    have hfm : (μ : Measure X).map S = (μ : Measure X) :=
      congrArg (fun p : ProbabilityMeasure X => (p : Measure X)) hf
    obtain ⟨V,hV,hv⟩ := (conditional_diffuse_iff_independent_with (μ : Measure X) hS (m : Measure U)).mp
      (hfm.symm ▸ hd)
    rw [hfm] at hv
    let P : ReplayPair μ m := ⟨fun x => (S x,V x), hS.prodMk hV, Subtype.ext hv⟩
    exact ⟨P,(graphScore_one_iff_ae μ hR hS).mpr ha⟩

/-- Full numerical part of VII 14.4.1. The fair Cantor spare is a special case
of the arbitrary atomless standard Borel spare allowed here. -/
theorem one_target_exact_worst_gap
    (μ : ProbabilityMeasure X) (m : ProbabilityMeasure U)
    [NullSingletonClass (μ : Measure X)] [NullSingletonClass (m : Measure U)]
    {i : X × U → X} (hi : Measurable i) (hinj : Injective i) {R : Set (X × X)} (hR : AnalyticSet R)
    (htrans : ∀ x y z : X, (x,y) ∈ R → (y,z) ∈ R → (x,z) ∈ R)
    (hprot : ∀ z : X × U, (i z,z.1) ∈ R ∧ (z.1,i z) ∈ R) :
    sSup (range (fun ν : ProbabilityMeasure X =>
      sSup (coupledScores μ ν R) - sSup (mapScores μ ν R))) =
      1-sSup (mapScores μ (protectedTarget μ m i) R) ∧
    1-sSup (mapScores μ (protectedTarget μ m i) R) =
      sInf (range (fun P : ReplayPair μ m =>
        (μ : Measure X).real {x | (x,(P.read x).1) ∉ R})) :=
  one_target_exact_worst_gap_with_sampling μ m (hasReplaySampling_of_atomless μ m)
    (nonempty_replayPair_of_atomless μ m) (hi.measurableEmbedding hinj) hR htrans hprot

/-- Literal three-way attainment in VII 14.4.1, with no sampling hypothesis
and independently of whether either numerical supremum is attained. -/
theorem one_target_all_three
    (μ : ProbabilityMeasure X) (m : ProbabilityMeasure U)
    [NullSingletonClass (m : Measure U)]
    {i : X × U → X} (hi : Measurable i) (hinj : Injective i) {R : Set (X × X)} (hR : AnalyticSet R)
    (htrans : ∀ x y z : X, (x,y) ∈ R → (y,z) ∈ R → (x,z) ∈ R)
    (hprot : ∀ z : X × U, (i z,z.1) ∈ R ∧ (z.1,i z) ∈ R) :
    ((∀ (ν : ProbabilityMeasure X) (q : CompactQuotaLaw μ ν),
      IsGreatest (coupledScores μ ν R) (q.measure.real R) →
      q.measure.real R ∈ mapScores μ ν R) ↔
    1 ∈ mapScores μ (protectedTarget μ m i) R) ∧
    (1 ∈ mapScores μ (protectedTarget μ m i) R ↔ HasDiffuseForward μ R) := by
  refine ⟨one_target_attainment_iff_with_sampling μ m (hasReplaySampling_of_atomless μ m) (hi.measurableEmbedding hinj) hR htrans hprot,?_⟩
  rw [protected_target_map_scores_eq_forward_scores μ m (hi.measurableEmbedding hinj) htrans hprot]
  exact perfect_replay_iff_diffuseForward μ m hR

end InvariantsUniversality.Transport.OneTarget
