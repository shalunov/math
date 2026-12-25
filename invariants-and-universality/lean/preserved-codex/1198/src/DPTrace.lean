import MeasureGeometry
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

/-! §11.9.8, lines 58–63. The range of the isometric pullback from the second
coordinate contains continuous products by simple approximation, and is all of
L¹ by Stone–Weierstrass and regularity on the topological square. -/

open MeasureTheory Set Function
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal
namespace DP45

variable {H : Type*} [TopologicalSpace H] [CompactSpace H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H] [MeasurableSpace (H × H)] [BorelSpace (H × H)]
  {μ : Measure H} [IsProbabilityMeasure μ]
  {Λ : Measure (H × H)} [IsProbabilityMeasure Λ]

omit [TopologicalSpace H] [CompactSpace H] [T2Space H] [BorelSpace H]
  [BorelSpace (H × H)] [IsProbabilityMeasure Λ] in
/-- Simple approximation in the first marginal. -/
theorem joining_first_l1 (hf : MeasurePreserving Prod.fst Λ μ)
    (hs : MeasurePreserving Prod.snd Λ μ)
    (hind : ∀ A : Set H, MeasurableSet A → ∃ E : Set H, MeasurableSet E ∧
      (Prod.fst ⁻¹' A : Set (H × H)) =ᵐ[Λ] Prod.snd ⁻¹' E) :
    ∀ g : Lp ℝ 1 μ, Lp.compMeasurePreserving Prod.fst hf g ∈
      range (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 1) ℝ Prod.snd hs) := by
  let F := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 1) ℝ Prod.fst hf
  let S := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 1) ℝ Prod.snd hs
  apply Lp.induction ENNReal.one_ne_top (fun g => F g ∈ range S)
  · intro c A hA hfin
    obtain ⟨E, hE, hAE⟩ := hind A hA
    refine ⟨indicatorConstLp 1 hE (measure_ne_top μ _) c, ?_⟩
    change Lp.compMeasurePreserving Prod.snd hs _ = Lp.compMeasurePreserving Prod.fst hf _
    rw [Lp.simpleFunc.coe_indicatorConst, Lp.indicatorConstLp_compMeasurePreserving,
      Lp.indicatorConstLp_compMeasurePreserving]
    apply Lp.ext
    exact indicatorConstLp_coeFn.trans
      ((indicator_ae_eq_of_ae_eq_set hAE.symm).trans indicatorConstLp_coeFn.symm)
  · rintro a b ha hb _ ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u + v, by rw [map_add, map_add, hu, hv]⟩
  · exact S.isometry.isClosedEmbedding.isClosed_range.preimage F.continuous

/-- The continuous functions that agree almost everywhere with a function of
the second coordinate form an algebra. The witness need only be measurable. -/
private noncomputable def secondAlgebra (Λ : Measure (H × H)) :
    Subalgebra ℝ C(H × H, ℝ) where
  carrier := {f | ∃ g : H → ℝ, Measurable g ∧ ⇑f =ᵐ[Λ] g ∘ Prod.snd}
  zero_mem' := ⟨fun _ => 0, measurable_const, Filter.EventuallyEq.rfl⟩
  one_mem' := ⟨fun _ => 1, measurable_const, Filter.EventuallyEq.rfl⟩
  add_mem' := by
    rintro f g ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
    exact ⟨u + v, hu.add hv, eu.add ev⟩
  mul_mem' := by
    rintro f g ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
    exact ⟨u * v, hu.mul hv, eu.mul ev⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, measurable_const, Filter.EventuallyEq.rfl⟩

omit [T2Space H] [BorelSpace (H × H)] [IsProbabilityMeasure Λ] in
/-- Each continuous product belongs to the pullback algebra. -/
private theorem continuous_product_mem_second (hf : MeasurePreserving Prod.fst Λ μ)
    (hs : MeasurePreserving Prod.snd Λ μ)
    (hind : ∀ A : Set H, MeasurableSet A → ∃ E : Set H, MeasurableSet E ∧
      (Prod.fst ⁻¹' A : Set (H × H)) =ᵐ[Λ] Prod.snd ⁻¹' E)
    (f g : C(H, ℝ)) :
    (⟨fun p => f p.1 * g p.2,
      (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)⟩ :
      C(H × H, ℝ)) ∈ secondAlgebra Λ := by
  let q := ContinuousMap.toLp 1 μ ℝ f
  obtain ⟨u, hu⟩ := joining_first_l1 hf hs hind q
  change Lp.compMeasurePreserving Prod.snd hs u = Lp.compMeasurePreserving Prod.fst hf q at hu
  have hq : ⇑q =ᵐ[μ] f := ContinuousMap.coeFn_toLp μ f
  have he := (Lp.coeFn_compMeasurePreserving q hf).trans
    (hq.comp_tendsto hf.quasiMeasurePreserving.tendsto_ae)
  rw [← hu] at he
  have hfg : ⇑f ∘ Prod.fst =ᵐ[Λ] ⇑u ∘ Prod.snd :=
    he.symm.trans (Lp.coeFn_compMeasurePreserving u hs)
  refine ⟨fun y => u y * g y, (Lp.stronglyMeasurable u).measurable.mul g.continuous.measurable, ?_⟩
  filter_upwards [hfg] with p hp
  exact congrArg (· * g p.2) hp

omit [BorelSpace (H × H)] [IsProbabilityMeasure Λ] in
private theorem second_separates (hf : MeasurePreserving Prod.fst Λ μ)
    (hs : MeasurePreserving Prod.snd Λ μ)
    (hind : ∀ A : Set H, MeasurableSet A → ∃ E : Set H, MeasurableSet E ∧
      (Prod.fst ⁻¹' A : Set (H × H)) =ᵐ[Λ] Prod.snd ⁻¹' E) :
    (secondAlgebra Λ).SeparatesPoints := by
  intro p q hpq
  by_cases h : p.1 = q.1
  · have h' : p.2 ≠ q.2 := fun e => hpq (Prod.ext h e)
    obtain ⟨g, h₀, h₁, _⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_singleton isClosed_singleton (disjoint_singleton.mpr h')
    refine ⟨_, ⟨_, continuous_product_mem_second hf hs hind 1 g, rfl⟩, ?_⟩
    change (1 : ℝ) * g p.2 ≠ 1 * g q.2
    simp [h₀ (mem_singleton _), h₁ (mem_singleton _)]
  · obtain ⟨f, h₀, h₁, _⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_singleton isClosed_singleton (disjoint_singleton.mpr h)
    refine ⟨_, ⟨_, continuous_product_mem_second hf hs hind f 1, rfl⟩, ?_⟩
    change f p.1 * (1 : ℝ) ≠ f q.1 * 1
    simp [h₀ (mem_singleton _), h₁ (mem_singleton _)]

variable [Λ.Regular]

/-- By Stone–Weierstrass the continuous products suffice. By regularity,
continuous functions are dense in L¹ of the full Borel square. -/
theorem joining_second_surjective (hf : MeasurePreserving Prod.fst Λ μ)
    (hs : MeasurePreserving Prod.snd Λ μ)
    (hind : ∀ A : Set H, MeasurableSet A → ∃ E : Set H, MeasurableSet E ∧
      (Prod.fst ⁻¹' A : Set (H × H)) =ᵐ[Λ] Prod.snd ⁻¹' E) :
    Surjective (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 1) ℝ Prod.snd hs) := by
  let S := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 1) ℝ Prod.snd hs
  let J := ContinuousMap.toLp (E := ℝ) 1 Λ ℝ
  have hclosed := S.isometry.isClosedEmbedding.isClosed_range
  have hsub : (secondAlgebra Λ : Set C(H × H, ℝ)) ⊆ J ⁻¹' range S := by
    rintro f ⟨g, hg, he⟩
    have hj : ⇑(J f) =ᵐ[Λ] g ∘ Prod.snd := (ContinuousMap.coeFn_toLp Λ f).trans he
    have hmem : MemLp g 1 μ := by
      rw [← hs.map_eq, memLp_map_measure_iff hg.aestronglyMeasurable hs.aemeasurable]
      exact (Lp.memLp (J f)).ae_eq hj
    refine ⟨hmem.toLp _, ?_⟩
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ hs).trans
      ((hmem.coeFn_toLp.comp_tendsto hs.quasiMeasurePreserving.tendsto_ae).trans hj.symm)
  intro z
  change z ∈ range S
  refine (ContinuousMap.toLp_denseRange ℝ Λ ℝ ENNReal.one_ne_top).induction_on z
    hclosed (fun f => ?_)
  exact closure_minimal hsub (hclosed.preimage J.continuous)
    (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _
      (second_separates hf hs hind) f)

/-- Recover every Borel event by pulling back a Borel event on the second factor. -/
theorem joining_eventTrace (hfst : Λ.map Prod.fst = μ) (hsnd : Λ.map Prod.snd = μ)
    (hind : ∀ A : Set H, MeasurableSet A → ∃ E : Set H, MeasurableSet E ∧
      (Prod.fst ⁻¹' A : Set (H × H)) =ᵐ[Λ] Prod.snd ⁻¹' E) :
    EventTrace Prod.snd Λ := by
  have hf : MeasurePreserving Prod.fst Λ μ := ⟨continuous_fst.measurable, hfst⟩
  have hs : MeasurePreserving Prod.snd Λ μ := ⟨continuous_snd.measurable, hsnd⟩
  intro A hA
  obtain ⟨g, hg⟩ := joining_second_surjective hf hs hind
    (indicatorConstLp 1 hA (measure_ne_top Λ _) (1 : ℝ))
  have he := Lp.coeFn_compMeasurePreserving g hs
  change Lp.compMeasurePreserving Prod.snd hs g = _ at hg
  rw [hg] at he
  have he' : A.indicator (fun _ => (1 : ℝ)) =ᵐ[Λ] ⇑g ∘ Prod.snd :=
    indicatorConstLp_coeFn.symm.trans he
  refine ⟨g ⁻¹' {1}, (Lp.stronglyMeasurable g).measurable (measurableSet_singleton _), ?_⟩
  filter_upwards [he'] with p hp
  change (p ∈ A) = (g p.2 = 1)
  change A.indicator (fun _ => (1 : ℝ)) p = g p.2 at hp
  by_cases h : p ∈ A <;> simp [← hp, h]

#print axioms joining_first_l1
#print axioms secondAlgebra
#print axioms continuous_product_mem_second
#print axioms second_separates
#print axioms joining_second_surjective
#print axioms joining_eventTrace

end DP45
