import IU1077ParallelLift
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

variable {B n : ℕ} (he : f.ker = normalClosure ({w^n} : Set L.Q))
    (hn : 2*(100*(B+(metric L).span w C δ+1)+100*(metric L).span w C δ)*(metric L).width δ < n)

include h hg eq hh line he hn

theorem small_new_normalizer (hf : Surjective f) {x y : L.Q}
    (bx : (metric L).d 1 x ≤ B) (by' : (metric L).d 1 y ≤ B)
    (mx : x ∈ zpowers w) (my : y ∈ zpowers w) (nx : x ≠ 1)
    {u : D} (c : f y * u = u * f x) : u ∈ zpowers (f w) := by
  obtain ⟨z,mem,m⟩ := (metric L).least_coset f hf u w
  have e : f y * f z = f z * f x := by
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp mem
    obtain ⟨j,hj⟩ := mem_zpowers_iff.mp mx
    have comm : Commute (f x) (u⁻¹*f z) := by
      rw [← hi,← hj,map_zpow]
      exact ((Commute.refl _).zpow_left _).zpow_right _
    rw [← mul_inv_cancel_left u (f z),← mul_assoc,c,mul_assoc,comm.eq,mul_inv_cancel_left,← mul_assoc,mul_inv_cancel_left]
  have v : y*z = z*x := by
    by_contra ne
    obtain ⟨a,k,l⟩ := parallel_lift h hg eq hh line f he hn bx by' mem m e ne
    have t : (z⁻¹*a)⁻¹ ∈ axisGroup g := by
      rw [eq] at mx k
      apply no_cross h hg mx nx
      rw [MulAut.conj_apply,inv_inv]
      exact k
    have ma : a ∈ track w z := by
      change z⁻¹*a ∈ zpowers w
      rw [eq]
      exact inv_mem_iff.mp t
    have low := (metric L).coset_gate hh line ((metric L).on_coset f mem m) 1
    rw [one_mul] at low
    unfold proj at l
    rw [(metric L).foot_same w ma,(metric L).foot_same w ma] at l
    exact l.not_ge low
  have k : z ∈ zpowers w := by
    rw [eq] at mx my ⊢
    apply no_cross h hg mx nx
    rw [MulAut.conj_apply,← v,mul_inv_cancel_right]
    exact my
  obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp k
  have l := (zpowers (f w)).mul_mem mem ((zpowers _).inv_mem (show f (w^i) ∈ zpowers (f w) by
    rw [map_zpow]; exact zpow_mem (mem_zpowers _) _))
  rw [mul_inv_cancel_right] at l
  exact inv_mem_iff.mp l

end
end IU1077.Cap.Filling
