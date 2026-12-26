import IU1636FinalPowers
import OwnerPower1634

/-! §16.3.4. Convert the final comparisons on the realized Boolean
algebra to cardinalities of the full named power sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal EastonBV EastonBV.Name IU1631
variable {B : Type} [CompleteBooleanAlgebra B]

/-- The lower test in the final comparison provides a new subset at
each step in the checked θ. Equality with every earlier subset has
value zero, so no shorter named graph can cover the resulting list. -/
theorem finalPower {κ θ : Cardinal.{0}} (hi : ℵ₀ ≤ θ)
    (hp : IU.Model1636.FinalPower B κ θ)
    (hh : (cardinalCollapseTruth θ : B) = ⊥) : Power B κ θ := by
  have next (i : Color θ) (g : ∀ j : Color θ, j < i → Color κ → B) :
      ∃ b : Color κ → B, ∀ j (hj : j < i), beq (bitsName b) (bitsName (g j hj)) = ⊥ := by
    obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType #(Set.Iio i))
    obtain ⟨b,hb⟩ := hp.2 _ (DeltaCount.stage_initial_small i) (fun t => g (e t) (e t).property)
    refine ⟨b,fun j hj => ?_⟩
    have he := hb (e.symm ⟨j,hj⟩)
    rw [e.apply_symm_apply] at he
    rw [bitsName_eq]
    exact he
  let step (i : Color θ) (g : ∀ j : Color θ, j < i → Color κ → B) := (next i g).choose
  let f : Color θ → Color κ → B := wellFounded_lt.fix step
  have ht (i j : Color θ) (hji : j < i) : beq (bitsName (f i)) (bitsName (f j)) = ⊥ := by
    have he : f i = step i (fun k _ => f k) := wellFounded_lt.fix_eq step i
    rw [he]
    exact (next i (fun k _ => f k)).choose_spec j hji
  obtain ⟨D,hD⟩ := hp.1
  refine powerFromList hi hh f ?_ D ?_
  · intro i j hne
    rcases lt_or_gt_of_ne hne with hij|hji
    · rw [beq_symm]; exact ht _ _ hij
    · exact ht _ _ hji
  · intro g
    simp only [bitsName_eq]
    exact hD g

/-- Reindex the donor's real streams along the checked ω. The donor
supplies separation on every Boolean region. The density estimate
bounds the set of all Boolean membership vectors. -/
theorem realizedPower [Nontrivial B] {κ : Cardinal.{0}} (hi : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ)
    (hc : IU1631.CCC B) (hd : IU1631.DensityLE B κ)
    (hn : IU1633.Names.NamedContinuum B κ) : Power B ℵ₀ κ := by
  obtain ⟨hh,⟨x,hx⟩,_⟩ := (IU1633.Names.continuum_iff hi hp hc hd).mpr hn
  have hw : #ℕ = #(Color (ℵ₀ : Cardinal.{0})) := by rw [mk_nat,mk_ord_toType]
  obtain ⟨e⟩ := Cardinal.eq.mp hw
  let f (i : Color κ) (j : Color (ℵ₀ : Cardinal.{0})) := x i (e.symm j)
  have hs : #(Color (ℵ₀ : Cardinal.{0}) → B) ≤ #(Color κ) := by
    rw [mk_arrow,lift_id,lift_id,mk_ord_toType,mk_ord_toType]
    exact (power_le_power_right (size_le hi (count_of_ccc hi hc hd hp))).trans_eq hp
  obtain ⟨u⟩ := (Cardinal.le_def _ _).mp hs
  refine powerFromList hi hh f ?_ (Function.invFun u) ?_
  · intro i j hij
    rw [bitsName_eq]
    refine hx i j hij _ fun n => ?_
    have he := iInf_le (fun k => (f i k ⇨ f j k) ⊓ (f j k ⇨ f i k)) (e n)
    simp only [f,e.symm_apply_apply] at he
    exact le_antisymm (le_inf inf_le_left (le_himp_iff.mp (he.trans inf_le_left)))
      (le_inf inf_le_left (le_himp_iff.mp (he.trans inf_le_right)))
  · intro g
    refine top_unique (le_iSup_of_le (u g) ?_)
    rw [Function.leftInverse_invFun u.injective g,beq_refl]

end IU1634
end

#print axioms IU1634.finalPower
#print axioms IU1634.realizedPower
