import RCEquivalence
import RCChart
open Set Function Filter MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.GregoryFragment (ValueList EnumerationTest)
open InvariantsUniversality.HomogeneousHost
open EastonGround
noncomputable section
namespace InvariantsUniversality.RandomCollapse10B1
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsAndUniversality.MeasureGeometry
open InvariantsUniversality.Chapter8.ClassHitTests (fairHaar_atomless)

theorem join_right (p t : Cantor) (k : ℕ) : physicalInterleaveTape p t (2*k+1) = t k := by
  have ho : (2*k+1)%2 ≠ 0 := by omega
  have hd : (2*k+1)/2 = k := by omega
  simp only [physicalInterleaveTape,ho,↓reduceIte,hd]

theorem gen_join (p : Cantor) (z : TapeName) :
    generated (joinName p z) = generated z := by
  refine Set.Subset.antisymm (gen_map z (join_meas p)) ?_
  intro a ha
  refine ha _ (generated_closed _) fun k => ?_
  have e : joinName p z (2*k+1) = z k := by
    change ev z (physicalInterleaveTape p ⁻¹' bit (2*k+1)) = _
    rw [show physicalInterleaveTape p ⁻¹' bit (2*k+1) = bit k by
      ext t; exact iff_of_eq (congrArg (fun b => b = true) (join_right p t k)),ev_bit]
  exact e ▸ gen_bit (joinName p z) (2*k+1)

theorem join_diffuse (p : Cantor) : NullSingletonClass (fairHaar.map (physicalInterleaveTape p)) := by
  have : NullSingletonClass fairHaar := fairHaar_atomless
  constructor
  intro t
  rw [Measure.map_apply (join_meas p) (measurableSet_singleton _)]
  apply measure_mono_null _ (measure_singleton (μ := fairHaar) (fun k => t (2*k+1)))
  intro r h
  change physicalInterleaveTape p r = t at h
  exact funext fun k => (join_right p r k).symm.trans (congrFun h _)

theorem diffuse_reps {f : Cantor → Cantor} (mf : Measurable f)
    (hom : ∀ a b, actualTapeDegreeSame a b → actualTapeDegreeSame (f a) (f b))
    (ρ : Measure Cantor) [IsProbabilityMeasure ρ] [NullSingletonClass ρ] {φ : ℕ → Branch}
    (h : Cover φ) (r : reps (y f) ρ = ⊤) : Atomless (generatedY f) ∧ RandomAlgebra (generatedY f) := by
  have _ := xi_prob ρ φ h.identity
  have _ := xi_diffuse ρ φ
  exact random_algebra _ (xi ρ φ) ((equivalences mf hom ρ h).2.mpr r)

theorem random_of_translation {f : Cantor → Cantor} (mf : Measurable f)
    (hom : ∀ a b, actualTapeDegreeSame a b → actualTapeDegreeSame (f a) (f b))
    {φ : ℕ → Branch} (h : Cover φ) (tr : translated (y f)) :
    Atomless (generatedY f) ∧ RandomAlgebra (generatedY f) := by
  obtain ⟨p,hp⟩ := tr
  let μ := fairHaar.map (physicalInterleaveTape p)
  let g := physicalInterleaveTape p ∘ f
  have mp := join_meas p
  have mg : Measurable g := mp.comp mf
  have homg : ∀ a b, actualTapeDegreeSame a b → actualTapeDegreeSame (g a) (g b) :=
    fun a b d => ⟨physicalInterleaveTape_fixedBase_mono (hom a b d).1,
      physicalInterleaveTape_fixedBase_mono (hom a b d).2⟩
  have eg : y g = joinName p (y f) := name_comp x mf mp
  have pr : IsProbabilityMeasure μ := ⟨by
    rw [show μ = _ from (rfl : μ = fairHaar.map (physicalInterleaveTape p)),
      Measure.map_apply mp .univ,preimage_univ,measure_univ]⟩
  have di : NullSingletonClass μ := join_diffuse p
  have rep : reps (y g) μ = ⊤ := by
    rw [eg]
    apply top_unique
    refine hp.ge.trans (iSup_le fun w => ?_)
    exact (inf_le_inf le_rfl (random_map w fairHaar mp)).trans
      (le_iSup (fun z => degreeSameBoolean (joinName p (y f)) z ⊓ randomBoolean μ z) (joinName p w))
  have q := diffuse_reps mg homg μ h rep
  rwa [generatedY,eg,gen_join] at q

/-- §10.B.1, Random representatives in a collapse (inv:t:force). -/
theorem printed_random_representatives_10_B_1 :
  ∀ (f : Cantor → Cantor), Measurable f →
    (∀ a b, actualTapeDegreeSame a b → actualTapeDegreeSame (f a) (f b)) →
    ∀ (ρ : Measure Cantor), IsProbabilityMeasure ρ →
    ∀ (φ : ℕ → Branch), Cover φ →
    let i := ∀ N : Set Cantor, MeasurableSet N →
      (∀ a b, actualTapeDegreeSame a b → (a ∈ N ↔ b ∈ N)) → ρ N = 0 →
      ∃ s : Cantor, ∀ c, physicalTapeReducesTo s c → f c ∉ N
    let ii := randomBoolean (xi ρ φ) (y f) = ⊤
    let iii := (⨆ z : TapeName, degreeSameBoolean (y f) z ⊓ randomBoolean ρ z) = ⊤
    (i ↔ ii) ∧ (ii ↔ iii) ∧
    (NullSingletonClass ρ → ii → RandomAlgebra (generatedY f)) ∧
    ((Atomless (generatedY f) ∧ RandomAlgebra (generatedY f)) ↔
      ∃ p : Cantor, (⨆ z : TapeName,
        degreeSameBoolean (joinName p (y f)) (joinName p z) ⊓
          randomBoolean fairHaar z) = ⊤) := by
  intro f mf hom ρ pρ φ h
  have e := equivalences mf hom ρ h
  refine ⟨e.1,e.2,?_,⟨fun a => translation_of_random _ a.1 a.2,
    random_of_translation mf hom h⟩⟩
  intro dρ r
  exact (diffuse_reps mf hom ρ h (e.2.mp r)).2

example : Printed := printed_random_representatives_10_B_1
#check printed_random_representatives_10_B_1
#print axioms printed_random_representatives_10_B_1
end InvariantsUniversality.RandomCollapse10B1
