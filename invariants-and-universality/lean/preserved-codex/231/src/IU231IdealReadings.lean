import IU231Versions

/-! Least-Supports.tex 539–543 and 559–571, before the rank computation.
The pair events are taken for the original input map. -/
open Set Filter Topology MeasureTheory
open InvariantsUniversality.PrimeExtension
open scoped Classical Topology

namespace InvariantsUniversality.Resampling

theorem reflect_residual {A B : Type*} [TopologicalSpace A] [BaireSpace A]
    [TopologicalSpace B] {u : A → B} (p : IsOpenQuotientMap u)
    {S : Set B} (m : BaireMeasurableSet S) (h : u ⁻¹' S ∈ residual A) :
    S ∈ residual B := by
  obtain ⟨U,oU,e⟩ := m.compl.residualEq_isOpen
  have hn : ¬ U.Nonempty := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := p.surjective y
    have both : ∀ᶠ z in residual A, u z ∈ S ∧ (u z ∈ Sᶜ ↔ u z ∈ U) :=
      Eventually.and h ((tendsto_residual_of_isOpenMap p.continuous p.isOpenMap).eventually e.mem_iff)
    obtain ⟨z,hz,hs,he⟩ := (dense_of_mem_residual both).inter_open_nonempty
      (u ⁻¹' U) (oU.preimage p.continuous) ⟨x,hy⟩
    exact (he.mpr hz) hs
  exact e.mem_iff.mono fun y hy => not_not.mp fun n => hn ⟨y,hy.mp n⟩

theorem reflect_ae {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {u : A → B} {m : Measure A} {n : Measure B} (p : MeasurePreserving u m n)
    {S : Set B} (ms : NullMeasurableSet S n) (h : u ⁻¹' S ∈ ae m) :
    S ∈ ae n := by
  rw [mem_ae_iff,← p.measure_preimage ms.compl]
  exact mem_ae_iff.mp h

variable {X : ℕ → Type*} {Y : Type*} {I : BitIdeal ℕ} {f : Bank X → Y}
    {F : Y → Y → Prop} [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]

theorem probability_ideal (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [StandardBorelSpace Y] (hf : NullMeasurable f (Measure.infinitePi μ))
    (obs : Observes I f F) (hF : Equivalence F) (mF : MeasurableSet {p : Y × Y | F p.1 p.2}) :
    ∃ K : BitIdeal ℕ, K.sets = J (ae (pairLaw μ)) f F ∧ I.sets ⊆ K.sets ∧
      (K.sets = univ ↔ OneClass (ae (Measure.infinitePi μ)) f F) := by
  let K := testIdeal (ae (pairLaw μ)) (ae (tripleLaw μ)) f F hF
    (measure_tendsto measurePreserving_fst) (fun a => measure_tendsto (preserving_leftPair μ a))
    (fun a => reflect_ae measurePreserving_fst (completed_event μ hf mF a))
    (fun a b => reflect_ae (preserving_rightPair μ b) (completed_event μ hf mF a))
  refine ⟨K,rfl,source_subset obs _,all_iff_one_class (ae (pairLaw μ))
    (ae (Measure.infinitePi μ)) f F hF K rfl (measure_tendsto measurePreserving_fst)
    (measure_tendsto measurePreserving_snd) ?_⟩
  intro S hs
  exact (Measure.ae_ae_of_ae_prod (show ∀ᵐ p ∂pairLaw μ, p ∈ S from hs)).exists

variable [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)]
    [∀ i, Nonempty (X i)] [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y]

theorem category_ideal (hf : BaireMap f) (obs : Observes I f F) (hF : Equivalence F)
    (mF : MeasurableSet {p : Y × Y | F p.1 p.2}) :
    ∃ K : BitIdeal ℕ, K.sets = J (residual (Pair X)) f F ∧ I.sets ⊆ K.sets ∧
      (K.sets = univ ↔ OneClass (residual (Bank X)) f F) := by
  let K := testIdeal (residual (Pair X)) (residual (Triple X)) f F hF
    (tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst)
    (fun a => tendsto_residual_of_isOpenMap (openOnto_leftPair a).continuous
      (openOnto_leftPair a).isOpenMap)
    (fun a => reflect_residual isOpenQuotientMap_fst (baire_event hf mF a))
    (fun a b => reflect_residual (openOnto_rightPair b) (baire_event hf mF a))
  refine ⟨K,rfl,source_subset obs _,all_iff_one_class (residual (Pair X))
    (residual (Bank X)) f F hF K rfl
    (tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst)
    (tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd) ?_⟩
  intro S hs
  exact (dense_of_mem_residual (TauCeti.eventually_eventually_left_of_mem_residual hs)).nonempty

#print axioms reflect_residual
#print axioms reflect_ae
#print axioms probability_ideal
#print axioms category_ideal
end InvariantsUniversality.Resampling
