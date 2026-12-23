module
public import Ch17ExactMenuTheorem

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.BlockIncidence.WholeStar
open Ordinal
noncomputable section

def ladder (μ : Cardinal.{u}) := ⨆ i : ULift.{u} ℕ, Order.succ^[i.down] μ

theorem ladder_aleph_term (α : Ordinal.{u}) (n : ℕ) :
    Order.succ^[n] (ℵ_ α) = ℵ_ (α + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,Nat.cast_succ,← add_assoc,Cardinal.succ_aleph]

theorem ladder_aleph (α : Ordinal.{u}) : ladder (ℵ_ α) = ℵ_ (α + ω) := by
  unfold ladder
  have hLim := Ordinal.isSuccLimit_add α isSuccLimit_omega0
  have hLe (k : ℕ) : α + k < α + ω := (Ordinal.isNormal_add_right α).strictMono (natCast_lt_omega0 k)
  have hC (β : Ordinal.{u}) (hβ : β < α + ω) : ∃ n : ℕ, β < α + n := by
    rw [← Ordinal.iSup_add_natCast] at hβ
    exact Ordinal.lt_iSup_iff.mp hβ
  apply le_antisymm
  · apply ciSup_le'
    intro i
    rw [ladder_aleph_term]
    exact Cardinal.aleph_le_aleph.mpr (hLe i.down).le
  · rw [Cardinal.aleph_limit hLim]
    apply ciSup_le'
    intro β
    obtain ⟨n,hn⟩ := hC β.val β.property
    refine (Cardinal.aleph_le_aleph.mpr hn.le).trans ?_
    rw [← ladder_aleph_term]
    exact le_ciSup (f:=fun i : ULift.{u} ℕ => Order.succ^[i.down] (ℵ_ α)) Cardinal.bddAbove_of_small (ULift.up n)

theorem ladder_cof (α : Ordinal.{u}) : (ladder (ℵ_ α)).ord.cof = ℵ₀ := by
  rw [ladder_aleph,Cardinal.ord_aleph,Ordinal.cof_omega (Ordinal.isSuccLimit_add α isSuccLimit_omega0),
    Ordinal.cof_add _ omega0_ne_zero,Ordinal.cof_omega0]

theorem ladder_singular (α : Ordinal.{u}) : (ladder (ℵ_ α)).IsSingular := by
  rw [ladder_aleph,Cardinal.isSingular_aleph_iff]
  refine ⟨Ordinal.isSuccLimit_add α isSuccLimit_omega0,?_⟩
  rw [Ordinal.cof_add _ omega0_ne_zero,Ordinal.cof_omega0]
  have ho : (0 : Ordinal.{u}) < α + ω :=
    (zero_le : (0 : Ordinal.{u}) ≤ α + 0).trans_lt ((Ordinal.isNormal_add_right α).strictMono omega0_pos)
  exact Cardinal.aleph_zero ▸ Cardinal.aleph_lt_aleph.mpr ho

theorem ladder_degree_indices (α : Ordinal.{u}) :
    Cardinal.mk (MenuTheorem.InfLevel (ladder (ℵ_ α))) ≤ ℵ_ α := by
  rw [ladder_aleph]
  refine (MenuTheorem.level_card_le (α + ω)).trans ?_
  rw [Ordinal.card_add,Ordinal.card_omega0]
  exact (add_le_add α.card_le_aleph (Cardinal.aleph0_le_aleph α)).trans_eq
    (Cardinal.add_eq_self (Cardinal.aleph0_le_aleph α))

theorem continuum_dichotomy {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    2 ^ μ < ladder μ ∨ ladder μ < 2 ^ μ := by
  rcases Cardinal.mem_range_aleph_iff.mpr hμ with ⟨α,rfl⟩
  rcases lt_trichotomy (2 ^ ℵ_ α) (ladder (ℵ_ α)) with h|h|h
  · exact Or.inl h
  · have hC := Cardinal.lt_cof_ord_power (b:=2) (Cardinal.aleph0_le_aleph α) (by simp)
    rw [h,ladder_cof] at hC
    exact (hC.not_ge (Cardinal.aleph0_le_aleph α)).elim
  · exact Or.inr h

#print axioms ladder_singular
#print axioms ladder_degree_indices
#print axioms continuum_dichotomy
end
end IU.Root.BlockIncidence.WholeStar
