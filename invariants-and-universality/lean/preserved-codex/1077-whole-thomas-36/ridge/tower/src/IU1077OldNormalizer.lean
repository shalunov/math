import IU1077BoundedTorsion
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

open scoped Pointwise
include h

theorem old_prime {x : L.Q} (nx : x ≠ 1) (fx : IsOfFinOrder x) : (orderOf x).Prime := by
  have o := h.finite_control _ fx.finite_zpowers
  rw [Nat.card_zpowers] at o
  exact o.resolve_left (mt orderOf_eq_one_iff.mp nx)

theorem old_normalizer {x : L.Q} (nx : x ≠ 1) (fx : IsOfFinOrder x) : SelfNormal x := by
  intro y hy
  have := fx.finite_zpowers
  have ymem : y ∈ normalizer (zpowers x : Set L.Q) := by
    apply mem_normalizer_iff_map_conj_eq.mpr
    let f := (MulAut.conj y).toMonoidHom
    change (zpowers x).map f = zpowers x
    apply Subgroup.eq_of_le_of_card_ge
    · rw [MonoidHom.map_zpowers]
      exact zpowers_le.mpr hy
    rw [Subgroup.card_map_of_injective (MulAut.conj y).injective]
  have mem : zpowers y ≤ normalizer (zpowers x : Set L.Q) := zpowers_le.mpr ymem
  have cl (n : ℕ) : MulAut.conj (y^n) x ∈ zpowers x :=
    (Subgroup.mem_normalizer_iff.mp (mem (pow_mem (mem_zpowers _) n)) x).mp (mem_zpowers _)
  let u (n : ℕ) : zpowers x := ⟨_,cl n⟩
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite u
  have yf : IsOfFinOrder y := by
    suffices o : IsOfFinOrder (y^(-(j:ℤ)+(i:ℤ))) by
      obtain ⟨k,nk,hk⟩ := isOfFinOrder_iff_zpow_eq_one.mp o
      exact isOfFinOrder_iff_zpow_eq_one.mpr ⟨_,mul_ne_zero
        (show -(j:ℤ)+(i:ℤ) ≠ 0 by omega) nk,by rw [zpow_mul,hk]⟩
    apply (h.torsion _ nx fx).2
    apply Commute.symm
    apply mul_inv_eq_iff_eq_mul.mp
    change MulAut.conj (y^(-(j:ℤ)+(i:ℤ))) x = x
    have a : MulAut.conj (y^i) x = MulAut.conj (y^j) x := congrArg Subtype.val e
    rw [zpow_add,zpow_neg,zpow_natCast,zpow_natCast,map_mul,MulAut.mul_apply,a,map_inv]
    exact MulEquiv.symm_apply_apply ..
  have a : (↑(zpowers x) * ↑(zpowers y) : Set L.Q).Finite :=
    (Set.finite_coe_iff.mp fx.finite_zpowers).mul (Set.finite_coe_iff.mp yf.finite_zpowers)
  rw [← coe_mul_of_right_le_normalizer_left _ _ mem] at a
  have fin := Set.finite_coe_iff.mpr a
  have q := old_prime h nx fx
  have dvd := Subgroup.card_dvd_of_le (show zpowers x ≤ zpowers x ⊔ zpowers y from le_sup_left)
  rw [Nat.card_zpowers] at dvd
  have k : orderOf x = Nat.card (zpowers x ⊔ zpowers y : Subgroup L.Q) := by
    rcases h.finite_control _ fin with one|p
    · exact (q.ne_one (Nat.eq_one_of_dvd_one (one ▸ dvd))).elim
    exact (Nat.prime_dvd_prime_iff_eq q p).mp dvd
  have l : zpowers x = zpowers x ⊔ zpowers y :=
    Subgroup.eq_of_le_of_card_ge le_sup_left (by rw [Nat.card_zpowers,k])
  exact (show zpowers y ≤ zpowers x by rw [l]; exact le_sup_right) (mem_zpowers _)

end
end IU1077.Cap.Filling
