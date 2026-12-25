import PrintedCompactBanachMaharamMonotonicity

/-! §11.9.8, lines 46–55. The public Maharam representation stores the
coordinates of the fair cube in finite words. Indexing the bits of those
words separately gives exactly the translations used in the proof. -/

open MeasureTheory Set Function Filter Cardinal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureExtensions
open RelativeDivisibility RelativeFairOrdinals
namespace DP45
noncomputable section

abbrev BitIndex := Σ p : (ℵ₁ : Cardinal.{0}).ord.ToType × ℕ, Fin (p.2 + 1)

theorem mk_bitIndex : #BitIndex = ℵ₁ := by
  let ι := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hι : #ι = ℵ₁ := mk_ord_toType _
  let a : ι → BitIndex := fun i => ⟨(i, 0), 0⟩
  let b : BitIndex → ι × (ℕ × ℕ) := fun i => (i.1.1, i.1.2, i.2.val)
  have ha : Injective a := fun _ _ he => congrArg (fun i : BitIndex => i.1.1) he
  have hb : Injective b := by
    rintro ⟨⟨i,n⟩, k⟩ ⟨⟨i',n'⟩, k'⟩ he
    obtain ⟨rfl,rfl,e⟩ : i = i' ∧ n = n' ∧ k.val = k'.val := by simpa [b] using he
    rw [Fin.ext e]
  refine le_antisymm ((mk_le_of_injective hb).trans_eq ?_) (hι ▸ mk_le_of_injective ha)
  simp only [mk_prod, lift_id, mk_nat, hι, aleph0_mul_aleph0]
  exact mul_eq_left aleph0_lt_aleph_one.le aleph0_lt_aleph_one.le aleph0_ne_zero

/-- Translation in the word coordinates of the homogeneous fair cube. -/
def shift (t : BitIndex → Bool) (w : OrdinalFairTape ℵ₁) : OrdinalFairTape ℵ₁ :=
  fun p k => w p k ^^ t ⟨p, k⟩

theorem shift_measurable (t : BitIndex → Bool) : Measurable (shift t) := by
  refine measurable_pi_iff.mpr fun p => measurable_pi_iff.mpr fun k => ?_
  exact (measurable_of_countable (fun x : Bool => x ^^ t ⟨p,k⟩)).comp
    ((measurable_pi_apply k).comp (measurable_pi_apply p))

theorem shift_cylinder (t : BitIndex → Bool) (s : Finset (LexStage ℵ₁))
    (w : OrdinalFairTape ℵ₁) :
    shift t ⁻¹' ordinalCylinder s w = ordinalCylinder s (shift t w) := by
  ext z
  constructor
  · intro h p hp
    funext k
    have e := congrFun (h p hp) k
    change z (ofLex p) k = (w (ofLex p) k ^^ t ⟨ofLex p, k⟩)
    rw [← e]
    simp [shift]
  · intro h p hp
    funext k
    change (z (ofLex p) k ^^ t ⟨ofLex p, k⟩) = w (ofLex p) k
    rw [h p hp]
    simp [shift]

theorem shift_preserving (η : Measure (OrdinalFairTape ℵ₁)) [IsProbabilityMeasure η]
    (hcyl : ∀ s w, η (ordinalCylinder s w) = ∏ p ∈ s, StageMass p) (t : BitIndex → Bool) :
    MeasurePreserving (shift t) η η := by
  have hm := shift_measurable t
  have : IsProbabilityMeasure (η.map (shift t)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨hm, ordinal_fair_probability_unique ℵ₁ fun s w => ?_⟩
  rw [Measure.map_apply hm (measurable_ordinalCylinder s w), shift_cylinder, hcyl, hcyl]

#print axioms mk_bitIndex
#print axioms shift_measurable
#print axioms shift_cylinder
#print axioms shift_preserving

end
end DP45
