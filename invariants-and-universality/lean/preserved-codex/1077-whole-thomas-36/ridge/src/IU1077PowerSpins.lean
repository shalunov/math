import IU1077AxisSeparation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) (w : G) (n : ℕ)

def wheel (a : G) := zpowers (MulAut.conj a (w^n))

theorem wheel_left (g a : G) :
    wheel w n (g*a) = (wheel w n a).map (MulAut.conj g).toMonoidHom := by
  rw [wheel,wheel,MonoidHom.map_zpowers,map_mul,MulAut.mul_apply]
  rfl

theorem wheel_same {a b : G} (h : b ∈ track w a) : wheel w n a = wheel w n b := by
  have mem : a⁻¹*b ∈ zpowers w := h
  obtain ⟨k,hk⟩ := mem_zpowers_iff.mp mem
  have t : MulAut.conj (w^k) (w^n) = w^n := by
    rw [MulAut.conj_apply,(((Commute.refl w).zpow_left k).pow_right n).eq,mul_inv_cancel_right]
  have f : b = a*w^k := by rw [hk,mul_inv_cancel_left]
  rw [wheel,wheel,f,map_mul,MulAut.mul_apply,t]

theorem wheel_track {a r : G} (hr : r ∈ wheel w n a) : r*a ∈ track w a := by
  obtain ⟨k,hk⟩ := mem_zpowers_iff.mp hr
  change a⁻¹*(r*a) ∈ zpowers w
  rw [← hk,← map_zpow,MulAut.conj_apply,inv_mul_cancel_right,inv_mul_cancel_left]
  exact zpow_mem (pow_mem (mem_zpowers _) _) _

theorem wheel_shift {a r : G} (hr : r ∈ wheel w n a) (x : G) :
    W.foot w a (r*x) = r * W.foot w a x := by
  rw [← W.foot_left, W.foot_same _ (wheel_track w n hr)]

theorem wheel_large {δ T : ℕ} (hh : W.FourPoint δ) (hw : ¬ IsOfFinOrder w)
    (hn : 2*T*W.width δ < n) {a r : G} (hr : r ∈ wheel w n a) (ne : r ≠ 1)
    (x : G) : T < W.proj w a x (r*x) := by
  obtain ⟨k,hk⟩ := mem_zpowers_iff.mp hr
  have nz : k ≠ 0 := fun e => ne (by rw [← hk,e,zpow_zero])
  have reg : ¬ IsOfFinOrder (MulAut.conj a w ^ k) := by
    intro hf
    obtain ⟨m,hm,e⟩ := isOfFinOrder_iff_zpow_eq_one.mp hf
    rw [← zpow_mul,← map_zpow] at e
    exact hw (isOfFinOrder_iff_zpow_eq_one.mpr
      ⟨k*m,mul_ne_zero nz hm,(MulAut.conj a).injective (e.trans (map_one _).symm)⟩)
  rw [proj,W.wheel_shift w n hr]
  have t := W.translation_at hh reg n (W.foot w a x)
  rw [← zpow_natCast,← zpow_mul,mul_comm k,zpow_mul,zpow_natCast,← map_pow,hk] at t
  by_contra! e
  exact hn.not_ge (t.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)))

end
end IU1077.Alphabet
