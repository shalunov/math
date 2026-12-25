import IU1853PrintedPolar

open Set Function MeasureTheory TopologicalSpace
open scoped Topology Cardinal

namespace InvariantsUniversality.Return.CountableSeparation

universe u

/-- A nonmember of the orthogonal is witnessed by an ideal member with
infinite intersection. Project that Borel incidence relation from an
actual Polish parameter space for the original ideal. -/
theorem analytic_compl_of_polar_codes {N : Type u} [Countable N]
    (I : PrintedIdeal N) (ha : AnalyticSet (analyticIdealCodes I)) :
    AnalyticSet (analyticIdealCodes (polar I))ᶜ := by
  classical
  obtain ⟨Z,t,hZ,f,hf,hr⟩ := analyticSet_iff_exists_polishSpace_range.1 ha
  let _ : MeasurableSpace (N → Bool) := borel _
  let _ : BorelSpace (N → Bool) := ⟨rfl⟩
  let _ : PolishSpace (N → Bool) := by constructor
  let _ : MeasurableSpace Z := borel _
  let _ : BorelSpace Z := ⟨rfl⟩
  let read (q : (N → Bool) × Z) (i : N) := f q.2 i && q.1 i
  have hc : Continuous read := by
    apply continuous_pi
    intro i
    have h : Continuous (fun p : Bool × Bool => p.1 && p.2) := continuous_of_discreteTopology
    have hi := continuous_apply (A := fun _ : N => Bool) i
    exact h.comp (((hi.comp hf).comp continuous_snd).prodMk (hi.comp continuous_fst))
  have hread (a : N → Bool) (z : Z) :
      bitSubset (read (a,z)) ∩ univ = bitSubset (f z) ∩ bitSubset a := by
    ext i
    simp [read,bitSubset]
  let E := read ⁻¹' {b : N → Bool | (bitSubset b ∩ univ).Infinite}
  have hm : MeasurableSet E := (measurableSet_infinite_read univ).preimage hc.measurable
  have he : (analyticIdealCodes (polar I))ᶜ = Prod.fst '' E := by
    ext a
    constructor
    · intro h
      by_contra hn
      apply h
      intro A hA
      let b (i : N) := decide (i ∈ A)
      have heb : bitSubset b = A := by ext i; simp [bitSubset,b]
      have hb : b ∈ analyticIdealCodes I := by
        change bitSubset b ∈ I.carrier
        rwa [heb]
      obtain ⟨z,hz⟩ := hr.symm.subset hb
      by_contra hfin
      apply hn
      refine ⟨(a,z),?_,rfl⟩
      change (bitSubset (read (a,z)) ∩ univ).Infinite
      rw [hread,hz,heb]
      exact hfin
    · rintro ⟨⟨b,z⟩,hb,rfl⟩ h
      change (bitSubset (read (b,z)) ∩ univ).Infinite at hb
      rw [hread] at hb
      exact hb (h (bitSubset (f z)) (hr.subset (mem_range_self z)))
  rw [he]
  exact hm.analyticSet.image_of_continuous continuous_fst

theorem analytic_pair_borel {N : Type u} [Countable N] (I : PrintedIdeal N)
    (hF : IsFrechet I) (ha : AnalyticSet (analyticIdealCodes I))
    (hb : AnalyticSet (analyticIdealCodes (polar I))) :
    MeasurableSet (analyticIdealCodes I) ∧ MeasurableSet (analyticIdealCodes (polar I)) := by
  have he : analyticIdealCodes (polar (polar I)) = analyticIdealCodes I := by
    unfold analyticIdealCodes
    rw [polar_polar_carrier hF]
  have he' := analytic_compl_of_polar_codes (polar I) hb
  rw [he] at he'
  exact ⟨ha.measurableSet_of_compl he',hb.measurableSet_of_compl (analytic_compl_of_polar_codes I ha)⟩

/-- The same embedding and accumulation set represent the polar when
the original partition is read in the other order. -/
def polarRepresentation {N : Type u} {I : PrintedIdeal N} (hF : IsFrechet I)
    (R : CantorRepresentation I) : CantorRepresentation (polar I) where
  e := R.e
  injective := R.injective
  discrete := R.discrete
  H := R.P
  P := R.H
  disjoint := R.disjoint.symm
  full := (union_comm _ _).trans R.full
  accumulation_nonempty := R.accumulation_nonempty
  ideal_iff := R.orthogonal_iff
  orthogonal_iff := by
    intro A
    change A ∈ (polar (polar I)).carrier ↔ _
    rw [polar_polar_carrier hF]
    exact R.ideal_iff A

/-- Apply the hyperspace argument twice to one partition. Its two
compact covers give the actual witness-number bounds on both sides. -/
theorem analytic_pair_same_partition {N : Type u} [Countable N] {I : PrintedIdeal N}
    (hF : IsFrechet I) (R : CantorRepresentation I)
    (ha : AnalyticSet (analyticIdealCodes I)) (hb : AnalyticSet (analyticIdealCodes (polar I))) :
    IsGδ R.H ∧ IsGδ R.P ∧ omegaWitnessNumber I ≤ ℵ₀ ∧ omegaWitnessNumber (polar I) ≤ ℵ₀ := by
  let S := polarRepresentation hF R
  obtain ⟨hH,F,hF',hP⟩ := actual_analytic_cantorRepresentation_sigmaCompact R ha
  obtain ⟨hP',G,hG,hH'⟩ := actual_analytic_cantorRepresentation_sigmaCompact S hb
  refine ⟨hH,hP',?_,?_⟩
  · rw [printed_1851_omegaWitnessNumber_eq_compactCoverNumber R]
    exact compactCoverNumber_le_aleph0_of_actual_sequence hF' hP
  · rw [printed_1851_omegaWitnessNumber_eq_compactCoverNumber S]
    exact compactCoverNumber_le_aleph0_of_actual_sequence hG hH'

theorem analytic_separated_pair_countable {N : Type u} [Countable N] [Infinite N]
    (I : PrintedIdeal N) (hF : IsFrechet I) (ha : AnalyticSet (analyticIdealCodes I))
    (hb : AnalyticSet (analyticIdealCodes (polar I))) (hs : IsCountablySeparated I) :
    omegaWitnessNumber I ≤ ℵ₀ ∧ omegaWitnessNumber (polar I) ≤ ℵ₀ := by
  obtain ⟨R⟩ := cantorRepresentation_of_countablySeparated I hF hs
  exact (analytic_pair_same_partition hF R ha hb).2.2

/-- The converse in the classification theorem, via actual countable
intersections of countably generated ideals on each side. -/
theorem both_countable_implies_analytic {N : Type u} [Countable N]
    (I : PrintedIdeal N) (hF : IsFrechet I)
    (h : omegaWitnessNumber I ≤ ℵ₀ ∧ omegaWitnessNumber (polar I) ≤ ℵ₀) :
    AnalyticSet (analyticIdealCodes I) ∧ AnalyticSet (analyticIdealCodes (polar I)) := by
  let _ : PolishSpace (N → Bool) := by constructor
  have ha := (printed_1851_m_le_aleph0_iff_countableIntersection I hF).1 h.1
  have hb := (printed_1851_m_le_aleph0_iff_countableIntersection (polar I) (polar_isFrechet I)).1 h.2
  exact ⟨(measurableSet_codes_of_countableIntersection ha).analyticSet,
    (measurableSet_codes_of_countableIntersection hb).analyticSet⟩

#print axioms analytic_compl_of_polar_codes
#print axioms analytic_pair_borel
#print axioms analytic_pair_same_partition
#print axioms analytic_separated_pair_countable
#print axioms both_countable_implies_analytic

end InvariantsUniversality.Return.CountableSeparation
