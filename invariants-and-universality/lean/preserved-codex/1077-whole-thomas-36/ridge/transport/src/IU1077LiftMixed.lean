import IU1077MixedPeriod
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

open Alphabet
variable {B : ℕ} (hh : W.FourPoint δ) (l : 50000*(B+1) ≤ m)
  {E : Type} [Group E] (f : G →* E) (he : f.ker = normalClosure ({t} : Set G))

include he in
theorem wheel_killed {a r : G} (hr : r ∈ wheel t 1 a) : r ∈ f.ker := by
  have g : t ∈ f.ker := by rw [he]; exact subset_normalClosure rfl
  rw [wheel,pow_one] at hr
  exact (zpowers_le.mpr (show MulAut.conj a t ∈ f.ker from
    (show f.ker.Normal from inferInstance).conj_mem _ g a)) hr

include A hh l he
/-- A nonidentity torsion class in the mixed quotient has an old torsion
representative. A stabilized rail would kill that class altogether. -/
theorem torsion_lifts (hf : Surjective f) {y : E} (ny : y ≠ 1) (hy : IsOfFinOrder y) :
    ∃ x : G, IsConj (f x) y ∧ IsOfFinOrder x := by
  obtain ⟨x,cx,minimal⟩ := W.least_conjugate f hf y
  refine ⟨x,cx,?_⟩
  by_contra o
  obtain ⟨i,hi,ei⟩ := isOfFinOrder_iff_pow_eq_one.mp hy
  have hi' : x^i ∈ normalClosure ({t} : Set G) := by
    rw [← he,MonoidHom.mem_ker,map_pow]
    exact order_transfer cx i ei
  have ne : x^i ≠ 1 := fun e => o (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hi,e⟩)
  obtain ⟨a,r,hr,big,small⟩ := A.kernel_cut hh l hi' ne
  have best (u) : W.d 1 x ≤ W.d u (x*u) := by simpa only [one_mul] using minimal u 1 (one_mem _)
  have z := A.periodic_rail hh best (fun u => minimal u r (wheel_killed f he hr)) hr big small
  obtain ⟨k,hk⟩ := mem_zpowers_iff.mp (show a⁻¹*(x*a) ∈ zpowers t from z)
  have ft : f t = 1 := MonoidHom.mem_ker.mp (by rw [he]; exact subset_normalClosure rfl)
  have eq := congrArg f hk
  rw [map_mul,map_inv,map_mul,map_zpow,ft,one_zpow,eq_inv_mul_iff_mul_eq,mul_one] at eq
  have fx : f x = 1 := mul_right_cancel (eq.symm.trans (one_mul _).symm)
  obtain ⟨u,rfl⟩ := isConj_iff.mp cx
  exact ny (by rw [fx,mul_one,mul_inv_cancel])

end
end IU1077.Spin.Marking
