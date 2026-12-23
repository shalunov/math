module
public import LegalBankAssemblyExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.BlockIncidence.OpenReceiver.Bank
open IU.ValencyUpper
noncomputable section
variable {P : MenuNormalization.Palette.{u}} {κ m : Cardinal.{u}}
variable (M : Bank P κ m) (d : DegreeCode κ)

abbrev AtFirst := {a : M.Address // a.past = [] ∧ a.tip.q = d}

def firstSlot (a : AtFirst M d) : M.Slot d :=
  cast (congrArg M.Slot a.property.2) a.val.tip.slot

theorem firstSlot_inj : Function.Injective (firstSlot M d) := by
  rintro ⟨⟨⟨q,s,p⟩,past,h⟩,hp,hq⟩ ⟨⟨⟨r,t,p'⟩,past',h'⟩,hp',hr⟩ he
  change q = d at hq
  change r = d at hr
  subst q
  subst r
  change past = [] at hp
  change past' = [] at hp'
  subst past
  subst past'
  have e₁ : p = none := h.1
  have e₂ : p' = none := h'.1
  subst p
  subst p'
  change s = t at he
  subst t
  rfl

theorem firstSize (hInf : ℵ₀ ≤ d.value) : Cardinal.mk (AtFirst M d) ≤ d.value := by
  apply (Cardinal.mk_le_of_injective (firstSlot_inj M d)).trans
  simp only [Bank.Slot,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mk_ord_toType]
  exact (mul_le_mul' (M.menuBound d) le_rfl).trans_eq (Cardinal.mul_eq_self hInf)

/-- An eligible scope for reading a cut anchored in the first cell, not a
choice of a whole ambient high-degree graph vertex. -/
abbrev FirstContext :=
  Σ a : AtFirst M d, M.localX a.val × M.localB a.val

theorem firstContextSize (hInf : ℵ₀ ≤ d.value) : Cardinal.mk (FirstContext M d) ≤ d.value := by
  have hLocal (a : AtFirst M d) : Cardinal.mk (M.localX a.val × M.localB a.val) ≤ d.value := by
    simp only [Cardinal.mk_prod,Cardinal.lift_id]
    have hp := a.val.tip.Local.point_bound
    have ht := a.val.tip.Local.tag_bound
    change Cardinal.mk (M.localX a.val) ≤ a.val.tip.q.value at hp
    change Cardinal.mk (M.localB a.val) ≤ a.val.tip.q.value at ht
    rw [a.property.2] at hp ht
    exact (mul_le_mul' hp ht).trans_eq (Cardinal.mul_eq_self hInf)
  exact PacketTheorem.sigma_card_le hInf (firstSize M d hInf) hLocal

#print axioms firstContextSize
end
end IU.Root.BlockIncidence.OpenReceiver.Bank
