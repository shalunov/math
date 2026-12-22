module

public import ScheduleIntegrated
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.Bases
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Tactic.Linarith

/-! Compact Lusin restrictions by simultaneous inner regularity on a
countable basis and its complements. -/

public section

open scoped ENNReal BigOperators Classical Topology
open Set Filter MeasureTheory TopologicalSpace
open InvariantsUniversality.Transport.Quotas

namespace InvariantsUniversality.Transport.MomentSchedule

variable {Z W : Type*} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [TopologicalSpace W] [SecondCountableTopology W] [MeasurableSpace W] [OpensMeasurableSpace W]

/-- Pointwise Lusin restriction for a measurable map: there is a compact
set of arbitrarily small complementary measure, without a boundedness
assumption or altering the map on any null set. -/
theorem exists_compact_continuousOn_measure_compl_lt
    (μ : Measure Z) [IsFiniteMeasure μ] [Measure.InnerRegularCompactLTTop μ]
    (f : Z → W) (hf : Measurable f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set Z, IsCompact K ∧ ContinuousOn f K ∧ μ Kᶜ < ε := by
  let A : Set (Set W) := insert univ (countableBasis W)
  let B := ↥A
  have : Countable B := ((countable_countableBasis W).insert _).to_subtype
  let b₀ : B := ⟨univ,mem_insert univ (countableBasis W)⟩
  obtain ⟨e,he,hes⟩ := ENNReal.exists_pos_sum_of_countable' hε (B × Bool)
  let E (j : B × Bool) : Set Z :=
    if j.2 then f ⁻¹' j.1.val else (f ⁻¹' j.1.val)ᶜ
  have hE (j : B × Bool) : MeasurableSet (E j) := by
    have ho : IsOpen j.1.val := by
      rcases mem_insert_iff.mp j.1.property with h | h
      · rw [h]
        exact isOpen_univ
      · exact (isBasis_countableBasis W).isOpen h
    have hm : MeasurableSet (f ⁻¹' j.1.val) := hf ho.measurableSet
    dsimp [E]
    split <;> first | exact hm | exact hm.compl
  have hL (j : B × Bool) :
      ∃ L : Set Z, L ⊆ E j ∧ IsCompact L ∧ μ (E j \ L) < e j :=
    (hE j).exists_isCompact_sdiff_lt (measure_ne_top μ _) (ne_of_gt (he j))
  choose L hsub hLc hmass using hL
  let U (j : B) := L (j,true) ∪ L (j,false)
  have hU (j : B) : IsCompact (U j) := (hLc (j,true)).union (hLc (j,false))
  let K : Set Z := ⋂ j, U j
  have hKc : IsCompact K :=
    (hU b₀).of_isClosed_subset (isClosed_iInter fun j => (hU j).isClosed) (iInter_subset U b₀)
  have hKmass : μ Kᶜ < ε := by
    have hcov : Kᶜ ⊆ ⋃ j : B × Bool, E j \ L j := by
      intro x hx
      have hn : ¬ ∀ j, x ∈ U j := fun H => hx (mem_iInter.mpr H)
      obtain ⟨j,hj⟩ := not_forall.mp hn
      by_cases h : x ∈ f ⁻¹' j.val
      · refine mem_iUnion.mpr ⟨(j,true),?_,fun ha => hj (Or.inl ha)⟩
        simpa [E] using h
      · refine mem_iUnion.mpr ⟨(j,false),?_,fun ha => hj (Or.inr ha)⟩
        simpa [E] using h
    exact ((measure_mono hcov).trans ((measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum fun j => (hmass j).le))).trans_lt hes
  refine ⟨K,hKc,(isBasis_countableBasis W).continuousOn_iff.mpr ?_,hKmass⟩
  intro C hC
  let j : B := ⟨C,mem_insert_of_mem _ hC⟩
  have ht : L (j,true) ⊆ f ⁻¹' C := by
    simpa [E,j] using hsub (j,true)
  have hh : L (j,false) ⊆ (f ⁻¹' C)ᶜ := by
    simpa [E,j] using hsub (j,false)
  refine ⟨(L (j,false))ᶜ,(hLc (j,false)).isClosed.isOpen_compl,?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨fun h => hh h hx.1,hx.2⟩
  · intro hx
    rcases mem_iInter.mp hx.2 j with hx' | hx'
    · exact ⟨ht hx',hx.2⟩
    · exact (hx.1 hx').elim

section Coverage

variable {Z L : Type*} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]

/-- Every actual probability law belongs to its own single schedule for
an arbitrary family of pointwise Borel payoffs, with increasing compact
restrictions and any prescribed thresholds strictly below one. -/
theorem exists_monotone_compact_borel_schedule
    (p : ProbabilityMeasure Z) [Measure.InnerRegularCompactLTTop (p : Measure Z)]
    (u : L → Z → ℝ) (hu : ∀ i, Measurable (u i))
    (α : ℕ → ℝ) (hα : ∀ n, α n < 1) :
    ∃ D : L → ℕ → Set Z, (∀ i, Monotone (D i)) ∧
      (∀ i n, IsCompact (D i n)) ∧ (∀ i n, ContinuousOn (u i) (D i n)) ∧
      ∀ i n, α n ≤ (p : Measure Z).real (D i n) := by
  have hC (i : L) (n : ℕ) :
      ∃ C : Set Z, IsCompact C ∧ ContinuousOn (u i) C ∧ α n ≤ (p : Measure Z).real C := by
    have hαn : 0 < 1 - α n := sub_pos.mpr (hα n)
    obtain ⟨C,hCc,hCu,hm⟩ := exists_compact_continuousOn_measure_compl_lt (p : Measure Z)
      (u i) (hu i) (ε := ENNReal.ofReal (1-α n)) (by simp [hαn.not_ge])
    have hmr : (p : Measure Z).real Cᶜ < 1 - α n := by
      have H := (ENNReal.toReal_lt_toReal (measure_ne_top (p : Measure Z) _) ENNReal.ofReal_ne_top).mpr hm
      simpa only [measureReal_def, ENNReal.toReal_ofReal hαn.le] using H
    have heq := measureReal_add_measureReal_compl (μ := (p : Measure Z)) hCc.isClosed.measurableSet
    rw [probReal_univ] at heq
    exact ⟨C,hCc,hCu,by linarith⟩
  choose C hCc hCu hCm using hC
  let D (i : L) : ℕ → Set Z := Nat.rec (C i 0) (fun n T => T ∪ C i (n+1))
  have hDc (i : L) (n : ℕ) : IsCompact (D i n) := by
    induction n with
    | zero => exact hCc i 0
    | succ n ih => exact ih.union (hCc i (n+1))
  refine ⟨D,fun i => monotone_nat_of_le_succ (fun n => subset_union_left),hDc,?_,?_⟩
  · intro i n
    induction n with
    | zero => exact hCu i 0
    | succ n ih =>
      exact ih.union_of_isClosed (hCu i (n+1)) (hDc i n).isClosed (hCc i (n+1)).isClosed
  · intro i n
    refine (hCm i n).trans (measureReal_mono ?_)
    cases n with
    | zero => exact subset_rfl
    | succ n => exact subset_union_right

end Coverage

section Outer

variable {X Y I : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- Only the genuinely finite dual values appear here. An infeasible
schedule has unbounded price values, i.e. extended value +infinity. -/
@[expose] def outerCompactScheduleFiniteValues
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (α : ℕ → ℝ)
    (u : Option I → X × Y → ℝ) (c : I → ℝ) : Set ℝ :=
  {v | ∃ D : Option I → ℕ → Set (X × Y),
    (∀ i, Monotone (D i)) ∧ (∀ i n, IsCompact (D i n)) ∧
    (∀ i n, ContinuousOn (u i) (D i n)) ∧ IsLUB (compactScheduleUnrestrictedValues μ ν D α u c) v}

/-- All scores of physically feasible couplings, with no schedule imposed. -/
@[expose] def feasiblePhysicalMomentValues
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (u : Option I → X × Y → ℝ) (c : I → ℝ) : Set ℝ :=
  {v | ∃ p : CompactQuotaLaw μ ν,
    (∀ i, (∫ z, u (some i) z ∂p.measure) = c i) ∧ (∫ z, u none z ∂p.measure) = v}

/-- The finite outer schedule price values form a physical and lower-cofinal
subset of the scores of all feasible physical couplings. In particular the
outer infimum agrees, including the infeasible and attainment cases. -/
theorem outer_compact_schedule_prices_physical_and_lower_cofinal
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (α : ℕ → ℝ)
    (hα : Tendsto α atTop (𝓝 1)) (hαlt : ∀ n, α n < 1)
    (u : Option I → X × Y → ℝ) (hu : ∀ i, Measurable (u i))
    (M : Option I → ℝ) (hM : ∀ i, 0 ≤ M i) (hb : ∀ i z, |u i z| ≤ M i)
    (c : I → ℝ) :
    outerCompactScheduleFiniteValues μ ν α u c ⊆ feasiblePhysicalMomentValues μ ν u c ∧
    ∀ v ∈ feasiblePhysicalMomentValues μ ν u c,
      ∃ w ∈ outerCompactScheduleFiniteValues μ ν α u c, w ≤ v := by
  constructor
  · rintro v ⟨D,_,hK,hD,hv⟩
    have T := fixed_compact_schedule_borel_moment_unrestricted_dual μ ν D α hα u hu
      M hM hb (fun i n => (hK i n).isClosed) hD c
    by_cases hF : ∃ p : ScheduleLaw μ ν D α, ∀ i, (∫ z, u (some i) z ∂p.val.measure) = c i
    · obtain ⟨p,hp,_,hV⟩ := T.1 hF
      exact ⟨p.val,hp,hV.unique hv⟩
    · obtain ⟨w,hw,hh⟩ := T.2 hF v
      exact (hh.not_ge (hv.1 hw)).elim
  · rintro v ⟨p,hp,rfl⟩
    obtain ⟨D,hmon,hK,hD,hm⟩ := exists_monotone_compact_borel_schedule p.val u hu α hαlt
    let q : ScheduleLaw μ ν D α := ⟨p,hm⟩
    have T := fixed_compact_schedule_borel_moment_unrestricted_dual μ ν D α hα u hu
      M hM hb (fun i n => (hK i n).isClosed) hD c
    obtain ⟨r,_,hr,hV⟩ := T.1 ⟨q,hp⟩
    exact ⟨∫ z, u none z ∂r.val.measure,⟨D,hmon,hK,hD,hV⟩,hr q hp⟩

/-- Exact outer-value and attainment reading of the lower-cofinality result.
Emptiness, rather than a real infimum of an empty set, is the +infinity case. -/
theorem outer_compact_schedule_price_infimum_and_attainment
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (α : ℕ → ℝ)
    (hα : Tendsto α atTop (𝓝 1)) (hαlt : ∀ n, α n < 1)
    (u : Option I → X × Y → ℝ) (hu : ∀ i, Measurable (u i))
    (M : Option I → ℝ) (hM : ∀ i, 0 ≤ M i) (hb : ∀ i z, |u i z| ≤ M i)
    (c : I → ℝ) :
    let A := outerCompactScheduleFiniteValues μ ν α u c
    let P := feasiblePhysicalMomentValues μ ν u c
    (A.Nonempty ↔ P.Nonempty) ∧
      (∀ v, IsGLB A v ↔ IsGLB P v) ∧ (∀ v, IsLeast A v ↔ IsLeast P v) := by
  dsimp only
  let A := outerCompactScheduleFiniteValues μ ν α u c
  let P := feasiblePhysicalMomentValues μ ν u c
  obtain ⟨hAP,hco⟩ := outer_compact_schedule_prices_physical_and_lower_cofinal μ ν α hα hαlt u hu M hM hb c
  have hL : lowerBounds A = lowerBounds P := by
    ext b
    constructor
    · intro hb' v hv
      obtain ⟨w,hw,hwv⟩ := hco v hv
      exact (hb' hw).trans hwv
    · intro hb' v hv
      exact hb' (hAP hv)
  have hN : A.Nonempty ↔ P.Nonempty := ⟨fun ⟨v,hv⟩ => ⟨v,hAP hv⟩,fun ⟨v,hv⟩ =>
    let ⟨w,hw,_⟩ := hco v hv
    ⟨w,hw⟩⟩
  refine ⟨hN,fun v => ?_,fun v => ?_⟩
  · change IsGreatest (lowerBounds A) v ↔ IsGreatest (lowerBounds P) v
    rw [hL]
  · constructor
    · intro h
      exact ⟨hAP h.1,hL ▸ h.2⟩
    · intro h
      obtain ⟨w,hw,hwv⟩ := hco v h.1
      have he : w = v := hwv.antisymm (h.2 (hAP hw))
      exact ⟨he ▸ hw,hL.symm ▸ h.2⟩

end Outer

section Recode

variable {A B X Y I : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace X] [MeasurableSpace Y]

private theorem map_compactQuotaLaw_measurable
    {μ : ProbabilityMeasure A} {ν : ProbabilityMeasure B}
    (p : CompactQuotaLaw μ ν) {f : A → X} {g : B → Y} (hf : Measurable f) (hg : Measurable g) :
    ∃ q : CompactQuotaLaw (μ.map f) (ν.map g), q.measure = p.measure.map (Prod.map f g) := by
  refine ⟨⟨p.val.map (Prod.map f g),?_,?_⟩,rfl⟩
  · apply Subtype.ext
    change (p.measure.map (Prod.map f g)).map Prod.fst = (μ : Measure A).map f
    rw [Measure.map_map measurable_fst (hf.prodMap hg)]
    change p.measure.map (f ∘ Prod.fst) = _
    rw [← Measure.map_map hf measurable_fst, compactQuotaLaw_map_fst]
  · apply Subtype.ext
    change (p.measure.map (Prod.map f g)).map Prod.snd = (ν : Measure B).map g
    rw [Measure.map_map measurable_snd (hf.prodMap hg)]
    change p.measure.map (g ∘ Prod.snd) = _
    rw [← Measure.map_map hg measurable_snd, compactQuotaLaw_map_snd]

private theorem probabilityMeasure_map_leftInverse
    (p : ProbabilityMeasure A) {f : A → X} {r : X → A}
    (hf : Measurable f) (hr : Measurable r) (h : Function.LeftInverse r f) :
    (p.map f).map r = p := by
  apply Subtype.ext
  change ((p : Measure A).map f).map r = (p : Measure A)
  rw [Measure.map_map hr hf, h.id, Measure.map_id]

/-- Measurable embedding with a measurable left inverse preserves the
whole set of feasible physical moment scores. The compact ambient budget
can be supported on an arbitrary Borel image; its topology was not
imposed on the original observation space. -/
theorem feasible_physical_moment_values_eq_of_measurable_retractions
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B)
    (u : Option I → A × B → ℝ) (hu : ∀ i, Measurable (u i)) (c : I → ℝ)
    {f : A → X} {g : B → Y} {r : X → A} {s : Y → B}
    (hf : Measurable f) (hg : Measurable g) (hr : Measurable r) (hs : Measurable s)
    (hfr : Function.LeftInverse r f) (hgs : Function.LeftInverse s g) :
    feasiblePhysicalMomentValues μ ν u c =
      feasiblePhysicalMomentValues (μ.map f) (ν.map g) (fun i => u i ∘ Prod.map r s) c := by
  let v : Option I → X × Y → ℝ := fun i => u i ∘ Prod.map r s
  have hv (i : Option I) : Measurable (v i) := (hu i).comp (hr.prodMap hs)
  ext w
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨q,hq⟩ := map_compactQuotaLaw_measurable p hf hg
    have hval (i : Option I) :
        (∫ z, v i z ∂q.measure) = ∫ z, u i z ∂p.measure := by
      rw [hq,integral_map (hf.prodMap hg).aemeasurable (hv i).aestronglyMeasurable]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change u i (r (f z.1),s (g z.2)) = u i z
        rw [hfr z.1,hgs z.2]
    exact ⟨q,fun i => (hval (some i)).trans (hp i), hval none⟩
  · rintro ⟨q,hq,rfl⟩
    have hμ := probabilityMeasure_map_leftInverse μ hf hr hfr
    have hν := probabilityMeasure_map_leftInverse ν hg hs hgs
    obtain ⟨p,hp⟩ := map_compactQuotaLaw_measurable q hr hs
    let p' : CompactQuotaLaw μ ν := ⟨p.val,p.property.1.trans hμ,p.property.2.trans hν⟩
    have hval (i : Option I) :
        (∫ z, u i z ∂p'.measure) = ∫ z, v i z ∂q.measure := by
      change (∫ z, u i z ∂p.measure) = _
      rw [hp,integral_map (hr.prodMap hs).aemeasurable (hu i).aestronglyMeasurable]
      rfl
    exact ⟨p',fun i => (hval (some i)).trans (hq i),hval none⟩

end Recode

section CompactPresentation

noncomputable local instance : MetricSpace (ℕ → Bool) :=
  TopologicalSpace.metrizableSpaceMetric _

private def sparseCantorCode (i : Option ℕ) : ℕ → Bool :=
  fun n => decide (i = some n)

private theorem sparseCantorCode_injective : Function.Injective sparseCantorCode := by
  intro a b h
  have H (n : ℕ) : a = some n ↔ b = some n := by
    have hn := congrFun h n
    change decide (a = some n) = decide (b = some n) at hn
    simpa using hn
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some n =>
      have HH : (none : Option ℕ) = some n := (H n).mpr rfl
      simp at HH
  | some n => exact ((H n).mp rfl).symm

private theorem isClosed_range_sparseCantorCode : IsClosed (range sparseCantorCode) := by
  let T (i j : ℕ) : Set (ℕ → Bool) :=
    ((fun x : ℕ → Bool => x i) ⁻¹' {false}) ∪ ((fun x : ℕ → Bool => x j) ⁻¹' {false})
  have hT (i j : ℕ) : IsClosed (T i j) :=
    (isClosed_singleton.preimage (continuous_apply i)).union
      (isClosed_singleton.preimage (continuous_apply j))
  have heq : range sparseCantorCode = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), T i j := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      refine mem_iInter.mpr fun i => mem_iInter.mpr fun j => mem_iInter.mpr fun hh => ?_
      by_cases hi : a = some i
      · have hj : a ≠ some j := fun h => hh (Option.some.inj (hi.symm.trans h))
        exact Or.inr (by simp [sparseCantorCode,hj])
      · exact Or.inl (by simp [sparseCantorCode,hi])
    · intro hx
      by_cases hn : ∃ n, x n = true
      · obtain ⟨n,hn⟩ := hn
        refine ⟨some n,funext fun i => ?_⟩
        by_cases hi : n = i
        · subst i
          simp [sparseCantorCode,hn]
        · have hh := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx n) i) hi
          have hfalse : x i = false := by simpa [T,hn] using hh
          simp [sparseCantorCode,hi,hfalse]
      · refine ⟨none,funext fun i => ?_⟩
        have hfalse : x i = false := Bool.eq_false_of_not_eq_true (fun h => hn ⟨i,h⟩)
        simp [sparseCantorCode,hfalse]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => hT i j

/-- Any standard Borel space, including finite and countably infinite spaces,
is Borel isomorphic to an actual closed subspace of Cantor space. -/
theorem exists_closed_cantor_measurable_presentation
    (A : Type*) [MeasurableSpace A] [StandardBorelSpace A] :
    ∃ K : Set (ℕ → Bool), IsClosed K ∧ Nonempty (A ≃ᵐ ↥K) := by
  by_cases hc : Countable A
  · cases finite_or_infinite A with
    | inl hfin =>
      obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin A
      let f : Fin n → ℕ → Bool := fun i => sparseCantorCode (some i.val)
      have hf : Function.Injective f := fun a b h =>
        Fin.ext (Option.some.inj (sparseCantorCode_injective h))
      exact ⟨range f,(finite_range f).isClosed,⟨PolishSpace.Equiv.measurableEquiv
        (e.trans (Equiv.ofInjective f hf))⟩⟩
    | inr hinf =>
      obtain ⟨e⟩ := (nonempty_equiv_of_countable : Nonempty (A ≃ Option ℕ))
      let : StandardBorelSpace ↥(range sparseCantorCode) :=
        isClosed_range_sparseCantorCode.measurableSet.standardBorel
      exact ⟨range sparseCantorCode,isClosed_range_sparseCantorCode,
        ⟨PolishSpace.Equiv.measurableEquiv (e.trans
          (Equiv.ofInjective sparseCantorCode sparseCantorCode_injective))⟩⟩
  · exact ⟨univ,isClosed_univ,⟨(PolishSpace.measurableEquivNatBoolOfNotCountable hc).trans
       (MeasurableEquiv.Set.univ (ℕ → Bool)).symm⟩⟩

variable {A B I : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace A] [StandardBorelSpace B]

/-- The literal standard-Borel compact-presentation version of the outer
schedule result: both recodings are onto compact metric presentations. -/
theorem standardBorel_outer_moment_schedules_in_compact_presentations
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) (α : ℕ → ℝ)
    (hα : Tendsto α atTop (𝓝 1)) (hαlt : ∀ n, α n < 1)
    (u : Option I → A × B → ℝ) (hu : ∀ i, Measurable (u i))
    (M : Option I → ℝ) (hM : ∀ i, 0 ≤ M i) (hb : ∀ i z, |u i z| ≤ M i) (c : I → ℝ) :
    ∃ (K L : Set (ℕ → Bool)) (e : A ≃ᵐ ↥K) (f : B ≃ᵐ ↥L),
      IsClosed K ∧ IsClosed L ∧
      let V := outerCompactScheduleFiniteValues (μ.map e) (ν.map f) α
        (fun i => u i ∘ Prod.map e.symm f.symm) c
      let P := feasiblePhysicalMomentValues μ ν u c
      (V.Nonempty ↔ P.Nonempty) ∧
        (∀ z, IsGLB V z ↔ IsGLB P z) ∧ (∀ z, IsLeast V z ↔ IsLeast P z) := by
  obtain ⟨K,hK,⟨e⟩⟩ := exists_closed_cantor_measurable_presentation A
  obtain ⟨L,hL,⟨f⟩⟩ := exists_closed_cantor_measurable_presentation B
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK.isCompact
  let : CompactSpace ↥L := isCompact_iff_compactSpace.mp hL.isCompact
  refine ⟨K,L,e,f,hK,hL,?_⟩
  have hE := feasible_physical_moment_values_eq_of_measurable_retractions μ ν u hu c
    e.measurable f.measurable e.symm.measurable f.symm.measurable e.left_inv f.left_inv
  rw [hE]
  exact outer_compact_schedule_price_infimum_and_attainment (μ.map e) (ν.map f) α hα hαlt
    (fun i => u i ∘ Prod.map e.symm f.symm)
    (fun i => (hu i).comp (e.symm.measurable.prodMap f.symm.measurable)) M hM
    (fun i z => hb i (Prod.map e.symm f.symm z)) c

end CompactPresentation

end InvariantsUniversality.Transport.MomentSchedule

