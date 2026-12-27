import IU1077InitialFilling
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Development Function Subgroup Set

variable {L : Stage}

/-- Odd torsion cannot commensurate any infinite cyclic axis. -/
theorem no_torsion_axis (h : Eligible L) {x g : L.Q} (hx : x ≠ 1) (hf : IsOfFinOrder x)
    (hg : ¬ IsOfFinOrder g) {m n : ℤ} (hm : m ≠ 0)
    (e : MulAut.conj x (g^m) = g^n) : False := by
  obtain ⟨ho,ht⟩ := h.torsion x hx hf
  have iter (i : ℕ) : MulAut.conj (x^i) (g^(m^i)) = g^(n^i) := by
    induction i with
    | zero => rw [pow_zero,map_one,pow_zero,pow_zero]; rfl
    | succ i ih =>
      rw [pow_succ',map_mul,MulAut.mul_apply,pow_succ m,zpow_mul,map_zpow,ih,
          ← zpow_mul,mul_comm (n^i),zpow_mul,map_zpow,e,← zpow_mul,pow_succ' n]
  have t := iter (orderOf x)
  rw [pow_orderOf_eq_one,map_one] at t
  have he : m = n := ho.pow_injective (injective_zpow_iff_not_isOfFinOrder.mpr hg t)
  rw [← he,MulAut.conj_apply] at e
  have small := ht (g^m) ((mul_inv_eq_iff_eq_mul.mp e) : x*g^m = g^m*x)
  obtain ⟨k,hk,hp⟩ := isOfFinOrder_iff_pow_eq_one.mp small
  have zero : m * (k:ℤ) = 0 := injective_zpow_iff_not_isOfFinOrder.mpr hg (by
    dsimp only
    rw [zpow_mul,zpow_natCast,hp,zpow_zero])
  exact (mul_ne_zero hm (Int.ofNat_ne_zero.mpr hk.ne')) zero

/-- The cyclic finite-index branch for infinite subgroups cannot
conceal a finite kernel or an axis reversal by torsion. -/
theorem elementary_torsion_free (h : Eligible L) (K : Subgroup L.Q) [Infinite K]
    (g : K) [hi : (zpowers g).FiniteIndex] (x : K) (hf : IsOfFinOrder x) : x = 1 := by
  have hg : ¬ IsOfFinOrder g.val := by
    intro ht
    obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
    have u : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext he⟩
    have : Finite K := (finite_iff_finite_and_finiteIndex (zpowers g)).mpr
      ⟨u.finite_zpowers,hi⟩
    exact _root_.not_finite K
  by_contra ne
  obtain ⟨n,hn,_,k,eq⟩ := exists_pow_mem_of_index_ne_zero hi.index_ne_zero (MulAut.conj x g)
  refine no_torsion_axis h (x := x.val) (fun e => ne (Subtype.ext e))
    (K.subtype.isOfFinOrder hf) hg (m := n) (n := k) (Int.ofNat_ne_zero.mpr hn.ne') ?_
  rw [zpow_natCast,map_pow]
  exact congrArg (fun y : K => y.val) eq.symm

end
end IU1077.Cap.Filling
