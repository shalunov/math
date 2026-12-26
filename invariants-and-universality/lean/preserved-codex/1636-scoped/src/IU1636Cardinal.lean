module
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section
open Cardinal

namespace IU.Model1636

/-- Every countable sequence below the regular successor ℵ₂ is bounded.
CH bounds the sequences in each initial segment by ℵ₁. -/
theorem countable_power_of_ch (h : Cardinal.continuum.{0} = ℵ_ 1) :
    (ℵ_ 2 : Cardinal.{0}) ^ ℵ₀ = ℵ_ 2 := by
  let κ : Cardinal.{0} := Order.succ (ℵ_ 1)
  have he : κ = ℵ_ 2 := by rw [show κ = _ from succ_aleph 1, one_add_one_eq_two]
  rw [← he]
  have hr : κ.IsRegular := isRegular_succ (aleph0_le_aleph 1)
  have hcf : #ℕ < κ.ord.cof := by
    rw [mk_nat, hr.cof_ord]
    exact (aleph0_le_aleph 1).trans_lt (Order.lt_succ _)
  let pos (i : κ.ord.ToType) := (Ordinal.ToType.toOrd i).val
  have hp (i : κ.ord.ToType) : pos i < κ.ord := (Ordinal.ToType.toOrd i).property
  let encode (s : Σ i : κ.ord.ToType, ℕ → (pos i).ToType) (n : ℕ) : κ.ord.ToType :=
    Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd (s.2 n)).val,
      (Ordinal.ToType.toOrd (s.2 n)).property.trans (hp s.1)⟩
  have hs : Function.Surjective encode := by
    intro f
    let b := ⨆ n, pos (f n) + 1
    have hb : b < κ.ord := Ordinal.iSup_add_one_lt_of_lt_cof hcf fun n => hp (f n)
    let i : κ.ord.ToType := Ordinal.ToType.mk ⟨b, hb⟩
    have hi : pos i = b := congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
    have hf (n : ℕ) : pos (f n) < pos i := by
      rw [hi]
      exact Ordinal.lt_iSup_add_one (fun j => pos (f j)) n
    refine ⟨⟨i, fun n => Ordinal.ToType.mk ⟨pos (f n), hf n⟩⟩, ?_⟩
    funext n
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    simp only [encode, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
    rfl
  apply le_antisymm _ (self_le_power κ one_le_aleph0)
  calc
    κ ^ ℵ₀ = #(ℕ → κ.ord.ToType) := by rw [mk_arrow, lift_id, lift_id, mk_nat, mk_ord_toType]
    _ ≤ #(Σ i : κ.ord.ToType, ℕ → (pos i).ToType) := mk_le_of_surjective hs
    _ ≤ sum (fun _ : κ.ord.ToType => κ) := by
      rw [mk_sigma]
      refine sum_le_sum _ _ fun i => ?_
      rw [mk_arrow, lift_id, lift_id, mk_nat, mk_toType]
      have hsml : (pos i).card ≤ 𝔠 := by
        rw [h]
        exact Order.le_of_lt_succ (lt_ord.mp (hp i))
      exact (power_le_power_right hsml).trans (continuum_power_aleph0.trans_le
        (h.trans_le (Order.le_succ _)))
    _ = κ := by rw [sum_const, lift_id, lift_id, mk_ord_toType, mul_eq_self hr.aleph0_le]

/-- The power used in the count of names follows already from the upper displayed power. -/
theorem theta_power (h : (2 : Cardinal.{0}) ^ (ℵ_ 2) = ℵ_ 3) :
    (ℵ_ 3 : Cardinal.{0}) ^ (ℵ_ 2) = ℵ_ 3 := by
  rw [← h, ← power_mul, mul_eq_self (aleph0_le_aleph 2)]

#print axioms countable_power_of_ch
#print axioms theta_power
end IU.Model1636
