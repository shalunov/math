import IU1077Normalizer

set_option autoImplicit false
open scoped Classical Pointwise
namespace IU1077
noncomputable section
open Function MeasureTheory Subgroup Set Filter

variable {J D : Type} [Group J] [Group D] [Infinite J] [IsSimpleGroup J]
    [Group.FG J] [Group.FG D] [Infinite D]
    {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction (Witness J D) X] [MeasurableConstSMul (Witness J D) X]

/-- Untwisting the particular normalizer cocycle gives an a.e. orbit
homomorphism to the lamp/centre kernel. No orbit quotient of X is used. -/
theorem after_adjustment (hj : QuasiFinite J) (hd : QuasiFinite D)
    (f : (Probe D → Bool) → X) (hf : admissible J D f) :
    ∃ (F : Subgroup (J × D)) (c : Cocycle (Probe D) (Q F)),
      ∀ (ρ : Probe D →* Q F) (t : (Probe D → Bool) → Q F), Untwists c ρ t →
        ∃ u : (Probe D → Bool) → X, Measurable u ∧ (∀ y, {x | u x = y}.Countable) ∧
          ∀ g ∈ ρ.ker, ∀ᵐ x ∂fair (Probe D),
            ∃ w ∈ (witnessMap J D).ker, w • u x = u (shift g x) := by
  have : Countable (Witness J D) := witness_countable
  have := countable_fg J
  have := countable_fg D
  obtain ⟨F,B,a,mb,fb,inv,ha,hF⟩ := normalize hj hd f hf
  have : Countable (Q F) := (QuotientGroup.mk'_surjective (F.subgroupOf (NQ F))).countable
  obtain ⟨c,hc⟩ := to_normalizer a ha B mb inv hF
  refine ⟨F,c,?_⟩
  intro ρ t ht
  have hl (k : Q F) : ∃ w : Witness J D, witnessMap J D w ∈ NQ F ∧ cls F w = k := by
    obtain ⟨n,rfl⟩ := QuotientGroup.mk'_surjective (F.subgroupOf (NQ F)) k
    obtain ⟨w,hw⟩ := (witness_base hj hd).1 n.val
    have hn : witnessMap J D w ∈ NQ F := hw.symm ▸ n.property
    refine ⟨w,hn,?_⟩
    unfold cls
    rw [dite_eq_left hn]
    exact congrArg (QuotientGroup.mk' _) (Subtype.ext hw)
  choose l ml el using hl
  let u (x : Probe D → Bool) := (l (t x))⁻¹ • a x
  refine ⟨u,?_,?_,?_⟩
  · intro A mA
    have heq : u ⁻¹' A =
        ⋃ k : Q F, {x | t x = k} ∩ {x | (l k)⁻¹ • a x ∈ A} := by
      ext x
      simp [u]
    rw [heq]
    exact MeasurableSet.iUnion fun k => (ht.1 k).inter ((ha.1.const_smul (l k)⁻¹) mA)
  · intro y
    apply (countable_iUnion (fun k : Q F => ha.2.1 (l k • y))).mono
    intro x hx
    exact mem_iUnion.mpr ⟨t x, by rw [← show u x = y from hx]; exact (smul_inv_smul _ _).symm⟩
  intro g hg
  filter_upwards [fb,ht.2 g] with x hx he
  obtain ⟨w,hw,hn,he'⟩ := hc g x hx
  exact adjust_one (hF x hx) hw (ml _) (ml _) hn
    (by rw [el,el,← he',he,MonoidHom.mem_ker.mp hg,mul_one])

end
end IU1077
