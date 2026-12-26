import UnequalAxesTuplesExact

/-! §16.4.5, 3721 and 3729–3730. The input is ground GCH in the
ambient cardinal universe. The countable-power bound uses the small
sections lemma of the unequal-axes proof, before forcing. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal Ordinal
open InvariantsUniversality.MissingColors InvariantsUniversality.UnequalAxes
universe u

def GCH : Prop :=
  ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal.{u}) ^ c = Order.succ c

abbrev host : Cardinal.{u} := ℵ_ ω₁

structure Arithmetic (κ : Cardinal.{u}) : Prop where
  infinite : ℵ₀ ≤ κ
  singular : κ.IsSingular
  strong : κ.IsStrongLimit
  cofinality : κ.ord.cof = ℵ₁
  countable : κ ^ ℵ₀ = κ
  power : 2 ^ κ = Order.succ κ

theorem hostCofinality : host.{u}.ord.cof = ℵ₁ := by
  rw [host, ord_aleph, cof_omega (isSuccLimit_omega 1), cof_omega_one]

theorem hostSingular : host.{u}.IsSingular := by
  refine ⟨aleph0_le_aleph _, ?_⟩
  rw [hostCofinality]
  exact (aleph_lt_aleph.mpr (one_lt_omega0.trans omega0_lt_omega_one)).ne

theorem strongLimit_of_gch {κ : Cardinal.{u}} (h : GCH.{u}) (hs : κ.IsSingular) :
    κ.IsStrongLimit := by
  refine ⟨hs.pos.ne', ?_⟩
  intro c hc
  rcases lt_or_ge c ℵ₀ with hfin | hinf
  · exact (isStrongLimit_aleph0.isStrongPrelimit hfin).trans_le hs.aleph0_le
  · rw [h c hinf]
    exact hs.isSuccLimit.succ_lt hc

theorem countablePower {κ : Cardinal.{u}} (hs : κ.IsSingular) (hl : κ.IsStrongLimit)
    (hc : ℵ₀ < κ.ord.cof) : κ ^ ℵ₀ = κ := by
  have h := small_sections_card_le hs hl (A := Label ℵ₀)
    ((label_card ℵ₀).trans_lt hc)
  rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, label_card, label_card] at h
  exact h.antisymm (self_le_power _ one_lt_aleph0.le)

theorem arithmetic {κ : Cardinal.{u}} (h : GCH.{u}) (hk : κ = host) : Arithmetic κ := by
  subst κ
  have hs := hostSingular.{u}
  have hl := strongLimit_of_gch h hs
  exact ⟨hs.aleph0_le, hs, hl, hostCofinality,
    countablePower hs hl (aleph0_lt_aleph_one.trans_eq hostCofinality.symm),
    h _ hs.aleph0_le⟩

end IU1645
end

#print axioms IU1645.hostCofinality
#print axioms IU1645.hostSingular
#print axioms IU1645.strongLimit_of_gch
#print axioms IU1645.countablePower
#print axioms IU1645.arithmetic
