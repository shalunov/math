import IU1077Primitive
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

theorem conjugate_axis (f : MulAut L.Q) (z : L.Q) :
    (axisGroup z).map f.toMonoidHom = axisGroup (f z) := by
  ext y
  obtain ⟨x,rfl⟩ := f.surjective y
  constructor
  · rintro ⟨v,hv,he⟩
    have e : v = x := f.injective he
    subst v
    exact mem_centralizer_singleton_iff.mpr (by rw [← map_mul,← map_mul,
      mem_centralizer_singleton_iff.mp hv])
  intro h'
  exact ⟨x,mem_centralizer_singleton_iff.mpr (f.injective
    (by rw [map_mul,map_mul]; exact mem_centralizer_singleton_iff.mp h')),rfl⟩

include h

theorem no_invert {x w : L.Q} (hw : ¬ IsOfFinOrder w)
    (flip : MulAut.conj x w = w⁻¹) : False := by
  have fx : MulAut.conj (x^2) w = w := by
    rw [sq,map_mul,MulAut.mul_apply,flip,map_inv,flip,inv_inv]
  have comm : x^2 ∈ axisGroup w := mem_centralizer_singleton_iff.mpr
    (mul_inv_eq_iff_eq_mul.mp fx)
  by_cases e : x^2 = 1
  · have hf : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,e⟩
    by_cases he : x = 1
    · rw [he,map_one] at flip
      exact hw (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨2,by decide,by rw [sq]; exact eq_inv_iff_mul_eq_one.mp flip⟩)
    obtain ⟨k,hk⟩ := (h.torsion x he hf).1
    have hd := orderOf_dvd_iff_pow_eq_one.mpr e
    have hone : orderOf x ≠ 1 := fun ho => he (orderOf_eq_one_iff.mp ho)
    have b := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have he : x ∈ axisGroup (x^2) := mem_centralizer_singleton_iff.mpr
    ((Commute.refl _).pow_right 2)
  rw [equal_axis h hw comm e] at he
  rw [MulAut.conj_apply,mem_centralizer_singleton_iff.mp he,mul_inv_cancel_right] at flip
  exact hw (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨2,by decide,by rw [sq]; exact eq_inv_iff_mul_eq_one.mp flip⟩)

theorem no_cross {g x y : L.Q} (hg : ¬ IsOfFinOrder g)
    (hy : y ∈ axisGroup g) (hn : y ≠ 1) (hc : MulAut.conj x y ∈ axisGroup g) :
    x ∈ axisGroup g := by
  obtain ⟨w,e,hw,k,hk,ek⟩ := primitive h hg
  have nz : MulAut.conj x y ≠ 1 := fun he => hn ((MulAut.conj x).injective
    (he.trans (map_one _).symm))
  have a : zpowers w = zpowers (MulAut.conj x w) := by
    change zpowers w = zpowers ((MulAut.conj x).toMonoidHom w)
    rw [← MonoidHom.map_zpowers (MulAut.conj x).toMonoidHom,e]
    have t := conjugate_axis (MulAut.conj x) y
    rw [equal_axis h hg hy hn,equal_axis h hg hc nz] at t
    exact t.symm
  rcases (zpowers_eq_zpowers_iff hw).mp a with z|z
  · have com : Commute x w := mul_inv_eq_iff_eq_mul.mp z.symm
    rw [ek]
    exact mem_centralizer_singleton_iff.mpr (com.zpow_right _)
  exact (no_invert h hw z.symm).elim

end
end IU1077.Cap.Filling
