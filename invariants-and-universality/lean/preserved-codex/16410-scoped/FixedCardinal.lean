import Mathlib.SetTheory.Cardinal.Regular

/-!
Cardinal calculations for §16.4.10, lines 3779–3784.
The cofinality and strict inequalities are unconditional. Only the
strong limit and the two exponentiation identities use GCH.
-/

set_option autoImplicit false
set_option warningAsError true

universe u

namespace InvariantsUniversality.OmittedGroup

open Cardinal Ordinal Order

noncomputable abbrev fixedK : Cardinal.{u} := ℵ_ (ω₁ : Ordinal.{u})

def GCH : Prop := ∀ c : Cardinal.{u}, ℵ₀ ≤ c → 2 ^ c = Order.succ c

theorem fixedK_cof : (fixedK.{u}).ord.cof = ℵ₁ := by
  rw [fixedK, ord_aleph, cof_omega (isSuccLimit_omega _), cof_omega_one]

theorem alephTwo_lt_fixedK : ℵ_ 2 < fixedK.{u} := by
  apply aleph.strictMono
  exact lt_trans (by simpa using natCast_lt_omega0 2) omega0_lt_omega_one

theorem alephOne_lt_fixedK : ℵ₁ < fixedK.{u} :=
  aleph.strictMono (one_lt_omega0.trans omega0_lt_omega_one)

theorem fixedK_singular : (fixedK.{u}).IsSingular :=
  ⟨aleph0_le_aleph _, by rw [fixedK_cof]; exact alephOne_lt_fixedK.ne⟩

theorem fixedK_strongLimit (h : GCH.{u}) : (fixedK.{u}).IsStrongLimit := by
  refine ⟨fixedK_singular.pos.ne', ?_⟩
  intro c hc
  rcases lt_or_ge c ℵ₀ with hfin | hinf
  · exact (isStrongLimit_aleph0.isStrongPrelimit hfin).trans_le fixedK_singular.aleph0_le
  · rw [h c hinf]
    exact fixedK_singular.isSuccLimit.succ_lt hc

theorem fixedK_power (h : GCH.{u}) : (2 : Cardinal) ^< fixedK.{u} = fixedK.{u} := by
  apply le_antisymm
  · exact powerlt_le.mpr fun _ hx => ((fixedK_strongLimit h).isStrongPrelimit hx).le
  · by_contra! hlt
    exact (Cardinal.cantor _).not_ge (le_powerlt 2 hlt)

/-- A sequence is recovered from its graph. Each graph has size below the
cofinality, so Mathlib's count of small subsets of a strong limit applies. -/
theorem fixedK_sequence (h : GCH.{u}) : fixedK.{u} ^ ℵ₀ = fixedK.{u} := by
  refine le_antisymm ?_ (self_le_power _ one_le_aleph0)
  let X := (fixedK.{u}).ord.ToType
  have hX : #X = fixedK.{u} := mk_ord_toType _
  have hprod : #(ℕ × X) = fixedK.{u} := by
    simp only [mk_prod, mk_nat, lift_aleph0, Cardinal.lift_uzero, hX]
    exact Cardinal.mul_eq_right fixedK_singular.aleph0_le fixedK_singular.aleph0_le aleph0_pos.ne'
  have hstrong : IsStrongPrelimit #(ℕ × X) := by
    rw [hprod]
    exact (fixedK_strongLimit h).isStrongPrelimit
  let code (f : ℕ → X) : {s : Set (ℕ × X) // #s < (#(ℕ × X)).ord.cof} :=
    ⟨{p | p.2 = f p.1}, by
      rw [hprod, fixedK_cof]
      apply lt_of_le_of_lt _ aleph0_lt_aleph_one
      have hgraph : {p : ℕ × X | p.2 = f p.1} = Set.range (fun n => (n, f n)) := by
        ext ⟨n, y⟩
        simp [eq_comm]
      rw [hgraph]
      simpa using Cardinal.mk_range_le_lift (f := fun n => (n, f n))⟩
  have hinj : Function.Injective code := by
    intro f g e
    funext n
    have he : (n, f n) ∈ (code g).val := by rw [← e]; exact rfl
    exact he
  calc
    fixedK.{u} ^ ℵ₀ = #(ℕ → X) := by simp [hX]
    _ ≤ _ := Cardinal.mk_le_of_injective hinj
    _ = fixedK.{u} := (mk_subset_mk_lt_cof hstrong).trans hprod

end InvariantsUniversality.OmittedGroup

#print axioms InvariantsUniversality.OmittedGroup.fixedK_cof
#print axioms InvariantsUniversality.OmittedGroup.alephTwo_lt_fixedK
#print axioms InvariantsUniversality.OmittedGroup.alephOne_lt_fixedK
#print axioms InvariantsUniversality.OmittedGroup.fixedK_singular
#print axioms InvariantsUniversality.OmittedGroup.fixedK_strongLimit
#print axioms InvariantsUniversality.OmittedGroup.fixedK_power
#print axioms InvariantsUniversality.OmittedGroup.fixedK_sequence
