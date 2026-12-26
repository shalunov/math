import MBV.TailRead

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

/-- Finite degrees and all infinite degrees strictly below the ambient cardinal. -/
abbrev DegCode (ρ : Cardinal.{u}) := ULift.{u} ℕ ⊕ CardTail ρ ℵ₀ false

variable {ρ : Cardinal.{u}}

def degValue : DegCode ρ → Cardinal.{u}
  | .inl n => n.down
  | .inr i => entry i

theorem deg_lt (hr : ℵ₀ ≤ ρ) (d : DegCode ρ) : degValue d < ρ := by
  cases d with
  | inl n => exact (natCast_lt_aleph0 (n := n.down)).trans_le hr
  | inr i => exact i.property.2.1

theorem deg_hit {b : Cardinal.{u}} (hb : b < ρ) : ∃ d : DegCode ρ, degValue d = b := by
  rcases lt_or_ge b ℵ₀ with h | h
  · obtain ⟨n,hn⟩ := Cardinal.lt_aleph0.mp h
    exact ⟨.inl ⟨n⟩,hn.symm⟩
  · obtain ⟨i,he⟩ := tail_hit (s := false) h h hb (by simp)
    exact ⟨.inr i,he⟩

theorem deg_inj : Function.Injective (@degValue ρ) := by
  rintro (n | i) (m | j) eq
  · have h : n.down = m.down := Nat.cast_injective (R := Cardinal.{u}) eq
    exact congrArg Sum.inl (congrArg ULift.up h)
  · exact ((natCast_lt_aleph0 (n := n.down)).not_ge (j.property.1.trans_eq eq.symm)).elim
  · exact ((natCast_lt_aleph0 (n := m.down)).not_ge (i.property.1.trans_eq eq)).elim
  · exact congrArg Sum.inr (Subtype.ext (Ordinal.ToType.mk.symm.injective
      (Subtype.ext (Cardinal.aleph.injective eq))))

theorem deg_size {α : Ordinal.{u}} (he : ℵ_ α = ρ) : #(DegCode ρ) ≤ α.card + ℵ₀ := by
  have hi : ℵ₀ ≤ α.card + ℵ₀ := self_le_add_left _ _
  rw [DegCode,mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  exact Cardinal.add_le_of_le hi (mk_le_aleph0.trans hi) (tail_size he)

#print axioms DegCode
#print axioms degValue
#print axioms deg_lt
#print axioms deg_hit
#print axioms deg_inj
#print axioms deg_size
end MixedBV
end
