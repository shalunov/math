import IU1077MarkedSplit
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

variable (hh : W.FourPoint δ) (line : W.LinearAxis w C) {r : G}
include pr h min hh line

theorem trim_last (x : 6*W.span w C δ < W.proj w r c d)
    (y : 6*W.span w C δ < W.proj w r e l) : False := by
  obtain ⟨u,hu,i,g,j⟩ := W.side_cut hh line (a := r) (x := c) (y := d) (by omega)
  obtain ⟨v,hv,m,n,z⟩ := W.side_cut hh line (a := r) (x := e) (y := l) (by omega)
  have := (min a b c u v l t ⟨h.mark,h.opt,h.bc,(remote_cut pr h.cd i).1,
    ⟨r,hu,hv⟩,(remote_cut pr h.el m).2,h.lt,h.close⟩).1
  omega

theorem trim_first (x : 6*W.span w C δ < W.proj w r a b)
    (y : 6*W.span w C δ < W.proj w r c d) : False := by
  obtain ⟨u,hu,cut⟩ := split_mark pr h hh line x
  obtain ⟨v,hv,m,n,z⟩ := W.side_cut hh line (a := r) (x := c) (y := d) (by omega)
  obtain ⟨cv,vd⟩ := remote_cut pr h.cd m
  rcases cut with ⟨s,mk,opt⟩|⟨s,mk,opt⟩
  · have := (min a u v d e l t ⟨mk,opt,⟨r,hu,hv⟩,vd,h.de,h.el,h.lt,h.close⟩).1
    omega
  · have eq := (W.d_zero (u := v)).mpr rfl
    have vv := (remote_cut pr cv (z := v) (by omega)).2
    have := (min u b c v v v u ⟨mk,opt,h.bc,cv,W.bridge_self ..,vv,⟨r,hv,hu⟩,rfl⟩).1
    omega

theorem trim_outer (x : 6*W.span w C δ < W.proj w r a b)
    (y : 6*W.span w C δ < W.proj w r e l) : False := by
  obtain ⟨u,hu,cut⟩ := split_mark pr h hh line x
  obtain ⟨v,hv,m,n,z⟩ := W.side_cut hh line (a := r) (x := e) (y := l) (by omega)
  obtain ⟨ev,vl⟩ := remote_cut pr h.el m
  rcases cut with ⟨s,mk,opt⟩|⟨s,mk,opt⟩
  · have eq := (W.d_zero (u := v)).mpr rfl
    have vv := (remote_cut pr vl (z := v) (by omega)).1
    have := (min a u v v v l t ⟨mk,opt,⟨r,hu,hv⟩,vv,W.bridge_self ..,vl,h.lt,h.close⟩).1
    omega
  · have := (min u b c d e v u ⟨mk,opt,h.bc,h.cd,h.de,ev,⟨r,hv,hu⟩,rfl⟩).1
    omega

theorem unique_long (r : G) :
    let k := 6*W.span w C δ
    (W.proj w r c d ≤ k ∧ W.proj w r e l ≤ k) ∨
    (W.proj w r a b ≤ k ∧ W.proj w r e l ≤ k) ∨
    (W.proj w r a b ≤ k ∧ W.proj w r c d ≤ k) := by
  have s := trim_first pr h min hh line (r := r)
  have t := trim_outer pr h min hh line (r := r)
  have u := trim_last pr h min hh line (r := r)
  dsimp only
  by_cases ab : 6*W.span w C δ < W.proj w r a b
  · exact .inl ⟨le_of_not_gt (s ab),le_of_not_gt (t ab)⟩
  by_cases cd : 6*W.span w C δ < W.proj w r c d
  · exact .inr (.inl ⟨le_of_not_gt ab,le_of_not_gt (u cd)⟩)
  exact .inr (.inr ⟨le_of_not_gt ab,le_of_not_gt cd⟩)

end
end IU1077.Alphabet
