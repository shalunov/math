import IU1077FootDistance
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
/-- A failed lift of a short conjugacy equation forces the right
conjugand to preserve a filling track seen with large projection. -/
theorem parallel_lift {x y v z : L.Q} (bx : (metric L).d 1 x ≤ B) (by' : (metric L).d 1 y ≤ B)
    {u : D} (mem : u⁻¹*f z ∈ zpowers (f v))
    (least : ∀ t : L.Q, u⁻¹*f t ∈ zpowers (f v) → (metric L).d 1 z ≤ (metric L).d 1 t)
    (e : f y * f z = f z * f x) (ne : y*z ≠ z*x) :
    ∃ a, (z⁻¹*a)⁻¹*x*(z⁻¹*a) ∈ zpowers w ∧
      (metric L).slack w C δ < (metric L).proj w a 1 z := by
  let W := metric L
  let K := 100*(B+W.span w C δ+1)
  let P := spinning h hg eq hh line n K hn
  let r := y*z*(z*x)⁻¹
  have nr : r ≠ 1 := mt mul_inv_eq_one.mp ne
  have kr : r ∈ normalClosure ({w^n} : Set L.Q) := by
    rw [← he,MonoidHom.mem_ker]
    unfold r
    rw [map_mul,map_inv,map_mul,map_mul,e,mul_inv_cancel]
  have sub : ({w^n} : Set L.Q) ⊆ P.R 1 := singleton_subset_iff.mpr (by
    change w^n ∈ wheel w n 1
    rw [wheel_origin]; exact mem_zpowers _)
  obtain ⟨a,s,hs,big,small⟩ := P.cut_kernel W
    (local_spinning h hg eq hh line n K hn) _ sub kr nr
  have ks := in_kernel f he (a := a) (r := s) hs
  have le : W.slack w C δ ≤ P.e := by change W.slack w C δ ≤ W.span w C δ; unfold span; omega
  have d : W.d (r*z) (y*z) ≤ B := by
    rw [show y*z = r*z*x by unfold r; group,W.length_translate]
    exact bx
  have d' := (W.d_symm _ _).le.trans d
  obtain ⟨p,q⟩ := P.both_long (v := r*z) (b := y) (u := y*z) hs small
    ((W.projection_bound hh line _ _ _).trans (Nat.add_le_add by' le))
    ((W.projection_bound hh line _ _ _).trans (Nat.add_le_add d' le))
    ((W.optimal_projection f hh line (W.best_side f mem least y)
      (a := a) (n := n) hs ks).trans (Nat.add_le_add_left le _))
    ((W.optimal_projection f hh line (W.best_side' f mem least r)
      (a := a) (n := n) hs ks).trans (Nat.add_le_add_left le _)) big
  have t : B + 3*P.e < W.proj w (y⁻¹*a) 1 z := by rw [W.view_proj]; exact p
  have u' : B + 3*P.e < W.proj w (r⁻¹*a) 1 z := by rw [W.view_proj]; exact q
  have m := equal_tracks h hg eq hh line t u' (W.view_near d' w) (W.view_near d w)
  refine ⟨y⁻¹*a,?_,lt_of_le_of_lt (show W.slack w C δ ≤ B + 3*P.e by omega) t⟩
  change (y⁻¹*a)⁻¹*(r⁻¹*a) ∈ zpowers w at m
  convert m using 1
  unfold r
  group

end
end IU1077.Cap.Filling
