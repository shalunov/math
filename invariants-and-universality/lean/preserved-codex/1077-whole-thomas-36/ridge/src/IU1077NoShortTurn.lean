import IU1077CosetMinimum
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

theorem no_short_turn {b : L.Q} (hb : b ∈ zpowers w)
    (far : 4*(metric L).span w C δ < (metric L).d 1 b)
    {n : ℕ} (he : f.ker = normalClosure ({w^n} : Set L.Q))
    (hn : 2*((4*(metric L).d 1 b + 31*(metric L).span w C δ) +
      100*(metric L).span w C δ)*(metric L).width δ < n)
    {x : D} {z r : L.Q} (mem : x⁻¹*f z ∈ zpowers (f w))
    (least : ∀ u : L.Q, x⁻¹*f u ∈ zpowers (f w) → (metric L).d 1 z ≤ (metric L).d 1 u)
    (hr : r ∈ f.ker) (er : r*z = b*z*b⁻¹) : r = 1 := by
  let W := metric L
  let K := 4*W.d 1 b + 31*W.span w C δ
  let P := spinning h hg eq hh line n K hn
  by_contra ne
  rw [he] at hr
  have sub : ({w^n} : Set L.Q) ⊆ P.R 1 := singleton_subset_iff.mpr (by
    change w^n ∈ wheel w n 1
    rw [wheel_origin]; exact mem_zpowers _)
  obtain ⟨a,s,hs,big,small⟩ := P.cut_kernel W
    (local_spinning h hg eq hh line n K hn) _ sub hr ne
  have kr := in_kernel f he (a := a) (r := s) hs
  have le : W.slack w C δ ≤ P.e := by change W.slack w C δ ≤ W.span w C δ; unfold span; omega
  have t : W.d (b*z) (r*z) = W.d 1 b := by
    rw [er,W.length_translate,← W.d_left b 1 b⁻¹,mul_one,mul_inv_cancel,W.d_symm]
  have m : r*z ∈ track w (b*z) := by
    change (b*z)⁻¹*(r*z) ∈ zpowers w
    rw [er,inv_mul_cancel_left]
    exact (zpowers w).inv_mem hb
  have gate := W.coset_gate hh line (W.on_coset f mem least)
  have j := separate_sides h hg eq hh line (a := a) m (t ▸ far) (gate b) (gate r)
  apply Nat.not_le_of_lt big
  apply P.short_rectangle (b := b) (u := b*z) (v := r*z) hs small
    ((W.projection_bound hh line _ _ _).trans (Nat.add_le_add_left le _))
  · exact (W.projection_bound hh line _ _ _).trans (Nat.add_le_add t.le le)
  · exact j
  · exact (W.optimal_projection f hh line (W.best_side f mem least b)
      (a := a) (n := n) hs kr).trans (Nat.add_le_add_left le _)
  · exact (W.optimal_projection f hh line (W.best_side' f mem least r)
      (a := a) (n := n) hs kr).trans (Nat.add_le_add_left le _)

end
end IU1077.Cap.Filling
