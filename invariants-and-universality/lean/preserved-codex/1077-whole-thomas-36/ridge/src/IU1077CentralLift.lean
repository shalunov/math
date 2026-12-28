import IU1077NoShortTurn
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable {g w : L.Q} {C δ : ℕ} (hg : ¬ IsOfFinOrder g)
  (eq : zpowers w = axisGroup g) (hh : (metric L).FourPoint δ) (line : (metric L).LinearAxis w C)

variable {D : Type} [Group D] (f : L.Q →* D)

include h hg eq hh line
theorem central_lift {b : L.Q} (hb : b ∈ zpowers w)
    (far : 4*(metric L).span w C δ < (metric L).d 1 b)
    {n : ℕ} (he : f.ker = normalClosure ({w^n} : Set L.Q))
    (hn : 2*((4*(metric L).d 1 b + 31*(metric L).span w C δ) +
      100*(metric L).span w C δ)*(metric L).width δ < n)
    (hf : Surjective f) {x : D} (comm : Commute x (f w)) :
    x ∈ zpowers (f w) := by
  obtain ⟨z,mem,m⟩ := (metric L).least_coset f hf x w
  have c : Commute (f z) (f b) := by
    obtain ⟨k,hk⟩ := mem_zpowers_iff.mp mem
    obtain ⟨j,rfl⟩ := mem_zpowers_iff.mp hb
    rw [map_zpow,← mul_inv_cancel_left x (f z),← hk]
    exact (comm.mul_left ((Commute.refl _).zpow_left _)).zpow_right _
  have kr : b*z*b⁻¹*z⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_mul,map_inv,map_inv,c.symm.eq,
      mul_inv_cancel_right,mul_inv_cancel]
  have er := no_short_turn h hg eq hh line f hb far he hn mem m kr (inv_mul_cancel_right ..)
  have e : MulAut.conj z b = b := by
    have t := mul_inv_eq_one.mp er
    have s := mul_inv_eq_iff_eq_mul.mp t
    rw [MulAut.conj_apply,← s,mul_inv_cancel_right]
  have nb : b ≠ 1 := by
    intro t
    rw [(metric L).d_zero.mpr t.symm] at far
    omega
  have zv : z ∈ zpowers w := by
    rw [eq] at hb ⊢
    exact no_cross h hg hb nb (e.symm ▸ hb)
  obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp zv
  have l := (zpowers (f w)).mul_mem mem ((zpowers _).inv_mem (show f (w^i) ∈ zpowers (f w) by
    rw [map_zpow]; exact zpow_mem (mem_zpowers _) _))
  rw [mul_inv_cancel_right] at l
  exact inv_mem_iff.mp l

theorem eventually_central :
    ∃ N : ℕ, ∀ n : ℕ, N < n → ∀ {D : Type} [Group D] (φ : L.Q →* D), Surjective φ →
      φ.ker = normalClosure ({w^n} : Set L.Q) →
      axisGroup (φ w) = zpowers (φ w) := by
  obtain ⟨i,hi⟩ := (metric L).escapes (primitive_regular hg eq) (4*(metric L).span w C δ + 1)
  refine ⟨2*((4*(metric L).d 1 (w^i) + 31*(metric L).span w C δ) +
      100*(metric L).span w C δ)*(metric L).width δ,?_⟩
  intro n hn D inst φ hf he
  refine le_antisymm ?_ (zpowers_le.mpr (along _).property)
  intro x hx
  exact central_lift h hg eq hh line φ (pow_mem (mem_zpowers _) i) hi he hn hf
    (mem_centralizer_singleton_iff.mp hx)

end
end IU1077.Cap.Filling
