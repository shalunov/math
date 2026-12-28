import IU1077RailPolygon
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

open Alphabet
variable {E : Type} [Group E] {f : G →* E} {V : Alphabet E}
  (pr : W.Projects V f) (ft : f t = 1) (hm : 0 < m)
variable {a b c d e l last p : G} {K : ℕ}

variable (h : A.Detour V f K p a b c d e l last)
  (min : A.Shortest V f K p (W.d a b + W.d c d + W.d e l) (W.d a last))

include pr h in
theorem split_mark (hh : W.FourPoint δ)
    {r : G} (big : 6*(20*A.D) < A.lens r a b) :
    ∃ u, A.near r u ∧
      ((W.d a u < W.d a b ∧ W.d a p + W.d p u = W.d a u ∧ W.d a u = V.d (f a) (f u)) ∨
       (W.d u b < W.d a b ∧ W.d u p + W.d p b = W.d u b ∧ W.d u b = V.d (f u) (f b))) := by
  have tri : A.lens r a b ≤ A.lens r a p + A.lens r p b := W.d_triangle ..
  have mark := h.mark
  by_cases g : 60*A.D < A.lens r a p
  · obtain ⟨u,hu,k,i,j⟩ := A.cut_rail hh g
    have m := W.d_triangle a u b
    have n := W.d_triangle u p b
    exact ⟨_,hu,.inr ⟨by omega,by omega,
      (split_lift (u := u) pr h.opt (by omega)).2.1⟩⟩
  obtain ⟨u,hu,k,i,j⟩ := A.cut_rail hh (a := r) (x := p) (y := b) (by omega)
  have m := W.d_triangle a u b
  have n := W.d_triangle a p u
  exact ⟨_,hu,.inl ⟨by omega,by omega,(split_lift (u := u) pr h.opt (by omega)).1⟩⟩

variable (hh : W.FourPoint δ) {r : G}
include pr h min hh

theorem trim_last (x : 6*(20*A.D) < A.lens r c d)
    (y : 6*(20*A.D) < A.lens r e l) : False := by
  obtain ⟨u,hu,i,g,j⟩ := A.cut_rail hh (a := r) (x := c) (y := d) (by omega)
  obtain ⟨v,hv,m,n,z⟩ := A.cut_rail hh (a := r) (x := e) (y := l) (by omega)
  have := (min a b c u v l last ⟨h.mark,h.opt,h.bc,(remote_cut pr h.cd i).1,
    ⟨r,hu,hv⟩,(remote_cut pr h.el m).2,h.lt,h.close⟩).1
  omega

theorem trim_first (x : 6*(20*A.D) < A.lens r a b)
    (y : 6*(20*A.D) < A.lens r c d) : False := by
  obtain ⟨u,hu,cut⟩ := A.split_mark pr h hh x
  obtain ⟨v,hv,m,n,z⟩ := A.cut_rail hh (a := r) (x := c) (y := d) (by omega)
  obtain ⟨cv,vd⟩ := remote_cut pr h.cd m
  rcases cut with ⟨s,mk,opt⟩|⟨s,mk,opt⟩
  · have := (min a u v d e l last ⟨mk,opt,⟨r,hu,hv⟩,vd,h.de,h.el,h.lt,h.close⟩).1
    omega
  · have eq := (W.d_zero (u := v)).mpr rfl
    have vv := (remote_cut pr cv (z := v) (by omega)).2
    have := (min u b c v v v u ⟨mk,opt,h.bc,cv,A.trivial_gap _,vv,⟨r,hv,hu⟩,rfl⟩).1
    omega

theorem trim_outer (x : 6*(20*A.D) < A.lens r a b)
    (y : 6*(20*A.D) < A.lens r e l) : False := by
  obtain ⟨u,hu,cut⟩ := A.split_mark pr h hh x
  obtain ⟨v,hv,m,n,z⟩ := A.cut_rail hh (a := r) (x := e) (y := l) (by omega)
  obtain ⟨ev,vl⟩ := remote_cut pr h.el m
  rcases cut with ⟨s,mk,opt⟩|⟨s,mk,opt⟩
  · have eq := (W.d_zero (u := v)).mpr rfl
    have vv := (remote_cut pr vl (z := v) (by omega)).1
    have := (min a u v v v l last ⟨mk,opt,⟨r,hu,hv⟩,vv,A.trivial_gap _,vl,h.lt,h.close⟩).1
    omega
  · have := (min u b c d e v u ⟨mk,opt,h.bc,h.cd,h.de,ev,⟨r,hv,hu⟩,rfl⟩).1
    omega

theorem unique_long (r : G) :
    let k := 6*(20*A.D)
    (A.lens r c d ≤ k ∧ A.lens r e l ≤ k) ∨
    (A.lens r a b ≤ k ∧ A.lens r e l ≤ k) ∨
    (A.lens r a b ≤ k ∧ A.lens r c d ≤ k) := by
  have s := A.trim_first pr h min hh (r := r)
  have last := A.trim_outer pr h min hh (r := r)
  have u := A.trim_last pr h min hh (r := r)
  dsimp only
  by_cases ab : 6*(20*A.D) < A.lens r a b
  · exact .inl ⟨le_of_not_gt (s ab),le_of_not_gt (last ab)⟩
  by_cases cd : 6*(20*A.D) < A.lens r c d
  · exact .inr (.inl ⟨le_of_not_gt ab,le_of_not_gt (u cd)⟩)
  exact .inr (.inr ⟨le_of_not_gt ab,le_of_not_gt cd⟩)

end
end IU1077.Spin.Marking
