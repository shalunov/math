import IU1077RepeatedMarker
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

theorem index_span (hm : 2 ≤ m) (a : G) (p q : ℤ) :
    A.index (a*A.line q) ≤ A.index (a*A.line p)+3 := by
  by_contra! far
  let i := A.index (a*A.line p)
  have x := A.index_cut (a*A.line p)
  have y := A.index_cut (a*A.line q)
  obtain ⟨n,e⟩ := A.signal x y (k := i+1) (by unfold i; omega) (by unfold i; omega)
  obtain ⟨j,r⟩ := A.signal x y (k := i+2) (by unfold i; omega) (by unfold i; omega)
  have d : (m:ℤ) ∣ 1 := ⟨n-j,by rw [mul_comm,sub_mul]; omega⟩
  have := Int.le_of_dvd (by decide) d
  omega

theorem small_repeat (hm : 2 ≤ m) (a : G) (k : ℕ) :
    A.lens a 1 (A.f 1 ^ k) ≤ 6*A.D := by
  have g := A.index_span hm a⁻¹ 0 k
  have v := A.index_span hm a⁻¹ k 0
  simp only [line,zpow_zero,zpow_natCast] at g v
  rw [lens,post,post,W.d_left]
  exact A.few_steps v g

variable {B : ℕ} (hh : W.FourPoint δ) (l : 50000*(B+1) ≤ m)
  {E : Type} [Group E] (f : G →* E) (he : f.ker = normalClosure ({t} : Set G))
include hh l he
theorem survives : ¬ IsOfFinOrder (f (A.f 1)) := by
  intro bad
  obtain ⟨k,hk,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp bad
  have ker : A.f 1 ^ k ∈ normalClosure ({t} : Set G) := by
    rw [← he,MonoidHom.mem_ker,map_pow,eq]
  have ne : A.f 1 ^ k ≠ 1 := by
    intro e
    have b := A.P.mark_ahead A.repeated (show (0:ℤ) < k by omega)
    simp only [line,zpow_zero,zpow_natCast,e,A.P.zero] at b
    omega
  obtain ⟨a,_,_,big,_⟩ := A.kernel_cut hh l ker ne
  have := A.small_repeat (by omega) a k
  unfold threshold at big
  omega

end
end IU1077.Spin.Marking
