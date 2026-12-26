import AlgebraAPI1645
import WeakUpper1645

/-! Count every raw algebra name, paired with a condition. No equation,
    locality or groundness assumption on the operation fields is needed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}

/-- Smaller palettes use the same Boolean algebra, so the name count
    follows from the injection preserving all agreement values. -/
theorem valCount (hak : a ≤ κ) (count : #(Val B κ) = κ) : #(Val B a) ≤ κ := by
  have hcard : #(Color a) ≤ #(Color κ) := by rwa [mk_ord_toType, mk_ord_toType]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hcard
  have hi : Function.Injective (WeakAscent.promote (B := B) e) := by
    intro x y h
    exact (agree_eq_top_iff x y).mp ((WeakAscent.promote_agree e x y).symm.trans
      ((agree_eq_top_iff _ _).mpr h))
  exact (mk_le_of_injective hi).trans_eq count

namespace NameCount
variable {X Y : Type u}

theorem pair (hk : ℵ₀ ≤ κ) (hx : #X ≤ 2 ^ κ) (hy : #Y ≤ 2 ^ κ) :
    #(X × Y) ≤ 2 ^ κ := by
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' hx hy).trans_eq (mul_eq_self (hk.trans (cantor κ).le))

theorem maps (hk : ℵ₀ ≤ κ) (hx : #X ≤ κ) (hy : #Y ≤ 2 ^ κ) :
    #(X → Y) ≤ 2 ^ κ := by
  rw [mk_arrow, lift_id, lift_id]
  refine (power_le_power_right hy).trans
    ((power_le_power_left (power_ne_zero κ two_ne_zero) hx).trans_eq ?_)
  rw [← power_mul, mul_eq_self hk]

theorem group (hk : ℵ₀ ≤ κ) (hv : #(Val B a) ≤ κ) (hs : #B ≤ κ) :
    #(GroupName B a) ≤ 2 ^ κ := by
  let Fields := (Val B a → B) × Val B a ×
    (Val B a → Val B a) × (Val B a → Val B a → Val B a)
  let pack (G : GroupName B a) : Fields := (G.carrier, G.unit, G.inv, G.mul)
  let unpack (z : Fields) : GroupName B a := ⟨z.1,z.2.1,z.2.2.1,z.2.2.2⟩
  have h : Function.LeftInverse unpack pack := fun _ => rfl
  have hv' := hv.trans (cantor κ).le
  have hi := maps hk hv hv'
  exact (mk_le_of_injective h.injective).trans
    (pair hk (maps hk hv (hs.trans (cantor κ).le)) (pair hk hv' (pair hk hi (maps hk hv hi))))

theorem tensor [Finite I] (hk : ℵ₀ ≤ κ) (hv : #(Val B a) ≤ κ) (hs : #B ≤ κ) :
    #(TensorName B I a) ≤ 2 ^ κ := by
  let Fields := (I → GroupName B a) × GroupName B a × ((I → Val B a) → Val B a)
  let pack (T : TensorName B I a) : Fields := (T.input, T.output, T.op)
  let unpack (z : Fields) : TensorName B I a := ⟨z.1,z.2.1,z.2.2⟩
  have h : Function.LeftInverse unpack pack := fun _ => rfl
  have hi : #I < ℵ₀ := lt_aleph0_iff_finite.mpr inferInstance
  have hdom : #(I → Val B a) ≤ κ := by
    rw [mk_arrow, lift_id, lift_id]
    exact (power_le_power_right hv).trans (Cardinal.pow_le hk hi)
  have hg := group hk hv hs
  exact (mk_le_of_injective h.injective).trans
    (pair hk (maps hk (hi.le.trans hk) hg) (pair hk hg (maps hk hdom (hv.trans (cantor κ).le))))

end NameCount

theorem groupCount (hk : ℵ₀ ≤ κ) (hak : a ≤ κ) (hs : #B ≤ κ) (count : #(Val B κ) = κ) :
    #(B × GroupName B a) ≤ 2 ^ κ :=
  NameCount.pair hk (hs.trans (cantor κ).le) (NameCount.group hk (valCount hak count) hs)

theorem tensorCount [Finite I] (hk : ℵ₀ ≤ κ) (hak : a ≤ κ) (hs : #B ≤ κ)
    (count : #(Val B κ) = κ) : #(B × TensorName B I a) ≤ 2 ^ κ :=
  NameCount.pair hk (hs.trans (cantor κ).le) (NameCount.tensor hk (valCount hak count) hs)

end IU1645
end

#print axioms IU1645.valCount
#print axioms IU1645.groupCount
#print axioms IU1645.tensorCount
