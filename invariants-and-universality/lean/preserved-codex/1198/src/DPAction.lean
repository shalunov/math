import DPTape

/-! §11.9.8, lines 49–58, 63–69. Transport translation through the Maharam
isomorphism on indicators. All representatives are used modulo null sets. -/

open MeasureTheory Set Function Filter Cardinal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureExtensions
open RelativeDivisibility RelativeFairOrdinals
namespace DP45

variable {H : Type} [MeasurableSpace H]

/-- The action on events of two readings with the same law. The last clause
allows any representative of an event, in particular a coordinate cylinder. -/
theorem transport_indicators {G : Type} [MeasurableSpace G] (μ : Measure H)
    (p q : H → G) (hp : Measurable p) (hq : Measurable q) (he : μ.map p = μ.map q)
    (htrace : EventTrace p μ) :
    ∃ T : Set H → Set H, (∀ A, MeasurableSet A → MeasurableSet (T A)) ∧
      (∀ A, MeasurableSet A → μ (T A) = μ A) ∧
      (∀ A B, MeasurableSet A → MeasurableSet B → T (A ∩ B) =ᵐ[μ] T A ∩ T B) ∧
      ∀ E : Set G, MeasurableSet E → T (p ⁻¹' E) =ᵐ[μ] q ⁻¹' E := by
  classical
  have rep (A : Set H) : ∃ D : Set G, MeasurableSet D ∧ (MeasurableSet A → A =ᵐ[μ] p ⁻¹' D) := by
    by_cases ha : MeasurableSet A
    · obtain ⟨D, hd, h⟩ := htrace A ha
      exact ⟨D, hd, fun _ => h⟩
    · exact ⟨∅, MeasurableSet.empty, fun h => (ha h).elim⟩
  choose D hm hD using rep
  let T : Set H → Set H := fun A => q ⁻¹' D A
  have hrep (A : Set H) (ha : MeasurableSet A) (E : Set G) (hE : MeasurableSet E)
      (h : A =ᵐ[μ] p ⁻¹' E) : T A =ᵐ[μ] q ⁻¹' E := by
    have hs : ∀ᵐ z ∂μ.map p, z ∈ D A ↔ z ∈ E :=
      (ae_map_iff hp.aemeasurable ((hm A).iff hE)).mpr
        (((hD A ha).symm.trans h).mono (fun _ hx => Iff.of_eq hx))
    rw [he] at hs
    exact (ae_of_ae_map hq.aemeasurable hs).mono fun _ hx => propext hx
  refine ⟨T, fun A _ => hq (hm A), fun A ha => ?_, fun A B ha hb => ?_,
    fun E hE => hrep _ (hp hE) E hE EventuallyEq.rfl⟩
  · change μ (q ⁻¹' D A) = μ A
    rw [← Measure.map_apply hq (hm A), ← he, Measure.map_apply hp (hm A)]
    exact (measure_congr (hD A ha)).symm
  · exact hrep _ (ha.inter hb) (D A ∩ D B) ((hm A).inter (hm B))
      (ae_eq_set_inter (hD A ha) (hD B hb))

#print axioms transport_indicators

/-- The Maharam isomorphism transports all fair-cube translations, with a
single common family of measured bits. The first factor of the public relative
representation is the trivial sigma-algebra and is left fixed. -/
theorem translated_actions (μ : Measure H) [IsProbabilityMeasure μ]
    (hμ : AbsoluteHomogeneousLaw μ ℵ₁) :
    ∃ b : BitIndex → H → Bool, (∀ i, Measurable (b i)) ∧
      ∀ t : BitIndex → Bool, ∃ T : Set H → Set H,
      (∀ A, MeasurableSet A → MeasurableSet (T A)) ∧
      (∀ A, MeasurableSet A → μ (T A) = μ A) ∧
      (∀ A B, MeasurableSet A → MeasurableSet B → T (A ∩ B) =ᵐ[μ] T A ∩ T B) ∧
      ∀ i, T {x | b i x = true} =ᵐ[μ] {x | (b i x ^^ t i) = true} := by
  obtain ⟨f, η, hf, hη, hcyl, hmap, hread⟩ :=
    homogeneous_uncountable_product_recovered μ ⊥ bot_le aleph0_lt_aleph_one
      ((absoluteHomogeneousLaw_iff_relative_bottom μ).mp hμ)
  let G := View H ⊥ × OrdinalFairTape (ℵ₁ : Cardinal.{0})
  let p : H → G := fun x => (viewMap H ⊥ x, f x)
  have hp : Measurable p := (viewMap_measurable bot_le).prodMk hf
  have htr : EventTrace p μ := by
    intro A ha
    obtain ⟨D, hd, he⟩ := hread A ha
    exact ⟨D, hd, he.mono fun _ hx => propext hx.symm⟩
  let bit : BitIndex → G → Bool := fun i w => w.2 i.1 i.2
  have hbit (i : BitIndex) : Measurable (bit i) :=
    (measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp measurable_snd)
  refine ⟨fun i => bit i ∘ p, fun i => (hbit i).comp hp, fun t => ?_⟩
  let g : G → G := Prod.map id (shift t)
  have hg : Measurable g := measurable_id.prodMap (shift_measurable t)
  have he : μ.map p = μ.map (g ∘ p) := by
    rw [← Measure.map_map hg hp]
    change μ.map p = _ at hmap
    rw [hmap]
    unfold g
    rw [← Measure.map_prod_map _ _ measurable_id (shift_measurable t),
      Measure.map_id, (shift_preserving η hcyl t).map_eq]
  obtain ⟨T, hT, hpres, hinter, hcoord⟩ :=
    transport_indicators μ p (g ∘ p) hp (hg.comp hp) he htr
  exact ⟨T, hT, hpres, hinter, fun i =>
    hcoord {w | bit i w = true} (measurableSet_eq.preimage (hbit i))⟩

#print axioms translated_actions
end DP45
