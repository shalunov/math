import IU1077LiftHexagon
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G D : Type} [Group G] [Group D] {W : Alphabet G} {V : Alphabet D}
  {f : G →* D} {w : G} {C δ : ℕ}

variable {a b c d e l t p : G} {K : ℕ}

variable (pr : W.Projects V f)
  (h : W.Detour V f w C δ K p a b c d e l t)
  (min : W.Shortest V f w C δ K p (W.d a b + W.d c d + W.d e l) (W.d a t))

include pr h
theorem split_mark (hh : W.FourPoint δ) (line : W.LinearAxis w C)
    {r : G} (big : 6*W.span w C δ < W.proj w r a b) :
    ∃ u, W.CloseTo w C δ r u ∧
      ((W.d a u < W.d a b ∧ W.d a p + W.d p u = W.d a u ∧ W.d a u = V.d (f a) (f u)) ∨
       (W.d u b < W.d a b ∧ W.d u p + W.d p b = W.d u b ∧ W.d u b = V.d (f u) (f b))) := by
  have tri : W.proj w r a b ≤ W.proj w r a p + W.proj w r p b := W.d_triangle ..
  have mark := h.mark
  by_cases g : 3*W.span w C δ < W.proj w r a p
  · obtain ⟨u,hu,k,i,j⟩ := W.side_cut hh line g
    have m := W.d_triangle a u b
    have n := W.d_triangle u p b
    exact ⟨_,hu,.inr ⟨by omega,by omega,
      (split_lift (u := u) pr h.opt (by omega)).2.1⟩⟩
  obtain ⟨u,hu,k,i,j⟩ := W.side_cut hh line (a := r) (x := p) (y := b) (by omega)
  have m := W.d_triangle a u b
  have n := W.d_triangle a p u
  exact ⟨_,hu,.inl ⟨by omega,by omega,(split_lift (u := u) pr h.opt (by omega)).1⟩⟩

end
end IU1077.Alphabet
