import IU1073Base

/-! Borel presentation of the target and transport of §10.7.2. -/

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)

/-- This includes the empty space. A countable target uses one-hot codes. -/
theorem cantor_presentation_1073 (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] :
    ∃ S : Set Cantor, MeasurableSet S ∧ Nonempty (Y ≃ᵐ S) := by
  by_cases hY : Countable Y
  · obtain ⟨n, hn⟩ := Countable.exists_injective_nat Y
    let code (y : Y) : Cantor := fun i => decide (n y = i)
    have inj : Function.Injective code := by
      intro u v e
      have h := congrFun e (n v)
      exact hn (by simpa [code] using h)
    have emb := (measurable_of_countable code).measurableEmbedding inj
    exact ⟨Set.range code, emb.measurableSet_range, ⟨emb.equivRange⟩⟩
  · exact ⟨Set.univ, MeasurableSet.univ, ⟨(PolishSpace.measurableEquivNatBoolOfNotCountable
      hY).trans (MeasurableEquiv.Set.univ Cantor).symm⟩⟩

/-- Pull the fixed family back along a Borel isomorphism. The countable-fiber
witness is transported on the same conull set, with no saturation of the fibers. -/
theorem payload_on_standard_borel (hPayload : Payload1072)
    {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (F : Y → Y → Prop) (hF : Equivalence F)
    (mF : MeasurableSet {p : Y × Y | F p.1 p.2})
    (cF : ∀ y, {z | F y z}.Countable) :
    ∃ ψ : ℕ → Y → Cantor,
      (∀ j, Measurable (ψ j)) ∧
      (∀ y z, F y z → Set.range (fun i => ψ i y) = Set.range (fun i => ψ i z)) ∧
      ∀ (f : Cantor → Y), Measurable f →
        (∀ x y, actualTapeDegreeSame x y → F (f x) (f y)) →
        ∀ (b : Cantor) (G : Set Cantor), MeasurableSet G → fairHaar Gᶜ = 0 →
        (∀ u, {w | w ∈ G ∧ f (physicalInterleaveTape b w) = u}.Countable) →
        ∀ᵐ w ∂fairHaar, ∃ j, ψ j (f (physicalInterleaveTape b w)) = b := by
  obtain ⟨S, mS, ⟨e⟩⟩ := cantor_presentation_1073 Y
  let R (u v : S) := F (e.symm u) (e.symm v)
  have eqR : Equivalence R :=
    ⟨fun u => hF.refl (e.symm u), fun h => hF.symm h, fun h k => hF.trans h k⟩
  have mR : MeasurableSet {p : S × S | R p.1 p.2} :=
    mF.preimage ((e.symm.measurable.comp measurable_fst).prodMk
      (e.symm.measurable.comp measurable_snd))
  have cR (u : S) : {v | R u v}.Countable :=
    (cF (e.symm u)).preimage e.symm.injective
  have equivR (y z : Y) (h : F y z) : R (e y) (e z) := by
    simpa only [R, e.symm_apply_apply] using h
  obtain ⟨ψ, mψ, inv, recover⟩ := hPayload mS R eqR mR cR
  refine ⟨fun j => ψ j ∘ e, fun j => (mψ j).comp e.measurable,
    fun y z h => inv _ _ (equivR y z h), ?_⟩
  intro f mf hom b C mC hC count
  refine recover (e ∘ f) (e.measurable.comp mf)
    (fun x y h => equivR _ _ (hom x y h)) b C mC hC ?_
  intro v
  apply (count (e.symm v)).mono
  rintro w ⟨hw, he⟩
  exact ⟨hw, (e.symm_apply_apply _).symm.trans (congrArg e.symm he)⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices
