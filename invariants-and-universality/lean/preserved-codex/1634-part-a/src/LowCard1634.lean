import ExactTransfer1631
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max

/-! The three low successor cardinals in §16.3.4. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order Set IU1631
universe u

abbrev K1 : Cardinal.{u} := succ ℵ₀
abbrev K2 : Cardinal.{u} := succ K1
abbrev K3 : Cardinal.{u} := succ K2

theorem inf1 : ℵ₀ ≤ K1.{u} := le_succ _
theorem inf2 : ℵ₀ ≤ K2.{u} := inf1.trans (le_succ _)
theorem inf3 : ℵ₀ ≤ K3.{u} := inf2.trans (le_succ _)

variable {κ : Cardinal.{u}}

theorem stageBound (hκ : ℵ₀ ≤ κ) {X : Type u} (hX : #X ≤ κ)
    (f : X → Color (succ κ)) : ∃ b, ∀ x, f x < b := by
  have hc : Order.cof (Color (succ κ)) = succ κ := DeltaCount.stage_cof (isRegular_succ hκ)
  have : Nonempty (Color (succ κ)) := colorNonempty (hκ.trans (le_succ _))
  have : NoMaxOrder (Color (succ κ)) := (noTopOrder_iff_noMaxOrder _).1
    (Order.one_lt_cof_iff.1 ((one_lt_aleph0.trans_le hκ).trans ((lt_succ _).trans_eq hc.symm)))
  have hn : ¬ IsCofinal (range f) := fun h =>
    (mk_range_le.trans_lt (hX.trans_lt ((lt_succ _).trans_eq hc.symm))).not_ge (Order.cof_le h)
  obtain ⟨b,hb⟩ := not_isCofinal_iff_bddAbove.1 hn
  obtain ⟨z,hz⟩ := exists_gt b
  exact ⟨z, fun x => (hb (mem_range_self x)).trans_lt hz⟩

theorem toSmall {X : Type u} (hX : #X ≤ κ) : Nonempty (X ↪ Color κ) :=
  (Cardinal.le_def _ _).mp (hX.trans_eq (mk_ord_toType _).symm)

theorem smallSlice (hκ : ℵ₀ ≤ κ) (b : Color (succ κ)) : #(Iic b) ≤ κ := by
  rw [show Iic b = insert b (Iio b) by ext x; simp only [mem_Iic, mem_insert_iff, mem_Iio, le_iff_eq_or_lt]]
  exact mk_insert_le.trans ((add_le_add_left (le_of_lt_succ (DeltaCount.stage_initial_small b)) 1).trans_eq
    (add_eq_left hκ (one_lt_aleph0.le.trans hκ)))

theorem omegaSucc (hκ : ℵ₀ ≤ κ) (h : κ ^ ℵ₀ = κ) : (succ κ) ^ ℵ₀ = succ κ := by
  let I := Color (ℵ₀ : Cardinal.{u})
  let K := Color (succ κ)
  have hI : #I = ℵ₀ := mk_ord_toType _
  have hK : #K = succ κ := mk_ord_toType _
  have hω := hκ.trans (le_succ κ)
  have bnd := stageBound hκ (hI.le.trans hκ)
  let code (f : I → K) : (b : K) × (I → Iio b) :=
    ⟨(bnd f).choose, fun i => ⟨f i, (bnd f).choose_spec i⟩⟩
  have hc : Function.Injective code := by
    intro f g e
    exact congrArg (fun z : (b : K) × (I → Iio b) => (fun i => (z.2 i).val)) e
  have hs (b : K) : #(I → Iio b) ≤ succ κ := by
    rw [mk_arrow, lift_id, lift_id, hI]
    exact (power_le_power_right (le_of_lt_succ (DeltaCount.stage_initial_small b))).trans
      (h.le.trans (le_succ _))
  have hz : #(I → K) ≤ succ κ := (mk_le_of_injective hc).trans (by
    rw [mk_sigma]
    refine (sum_le_lift_mk_mul_iSup _).trans ?_
    rw [lift_id, hK]
    exact (mul_le_mul' le_rfl (ciSup_le' hs)).trans_eq (mul_eq_self hω))
  rw [mk_arrow, lift_id, lift_id, hI, hK] at hz
  exact le_antisymm hz (self_le_power _ one_lt_aleph0.le)

theorem lowPowers (h : (2 : Cardinal.{u}) ^ ℵ₀ = K1) :
    K1.{u} ^ ℵ₀ = K1 ∧ K2.{u} ^ ℵ₀ = K2 ∧ K3.{u} ^ ℵ₀ = K3 := by
  have h1 := SparseSpectrum.successor_power_of_gch le_rfl h le_rfl aleph0_pos.ne'
  have h2 := omegaSucc inf1 h1
  exact ⟨h1, h2, omegaSucc inf2 h2⟩

theorem finitePower {X : Type u} {n : ℕ} (hκ : ℵ₀ ≤ κ) (hx : #X ≤ κ) :
    #(Fin n → X) ≤ κ := by
  rw [mk_arrow, mk_fin, lift_natCast, lift_uzero]
  exact (power_le_power_right hx).trans (power_nat_le hκ)

theorem splitCode {X : Type u} [Nonempty X] (hX : #X ≤ κ) :
    ∃ (c : X → Color κ) (r : Color κ → X), ∀ x, r (c x) = x := by
  obtain ⟨c⟩ := toSmall hX
  exact ⟨c, Function.invFun c, Function.leftInverse_invFun c.injective⟩

end IU1634
