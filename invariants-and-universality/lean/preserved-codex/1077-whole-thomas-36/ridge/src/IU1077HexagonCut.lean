import IU1077OneLongSide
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

variable (V : Alphabet D) (pr : (metric L).Projects V f)
    {n : ℕ} (he : f.ker = normalClosure ({w^n} : Set L.Q))
    (hn : 2*(100*(metric L).span w C δ + 100*(metric L).span w C δ)*(metric L).width δ < n)
include h hg eq hh line pr he hn

theorem shortest_closes {K : ℕ} {p a b c d e l t : L.Q}
    (z : (metric L).Detour V f w C δ K p a b c d e l t)
    (m : (metric L).Shortest V f w C δ K p ((metric L).d a b +
      (metric L).d c d + (metric L).d e l) ((metric L).d a t)) :
    a = t := by
  let W := metric L
  let bnd := 100*W.span w C δ
  let P := spinning h hg eq hh line n bnd hn
  by_contra ne
  have sub : ({w^n} : Set L.Q) ⊆ P.R 1 := singleton_subset_iff.mpr (by
    change w^n ∈ wheel w n 1
    rw [wheel_origin]; exact mem_zpowers _)
  have kt : a⁻¹*t ∈ normalClosure ({w^n} : Set L.Q) := by
    rw [← he,MonoidHom.mem_ker,map_mul,map_inv,z.close,inv_mul_cancel]
  obtain ⟨r,s,hs,big,small⟩ := P.cut_between W
    (local_spinning h hg eq hh line n bnd hn) _ sub kt ne
  have kr := in_kernel f he (a := r) (r := s) hs
  have le : W.slack w C δ ≤ P.e := by change W.slack w C δ ≤ W.span w C δ; unfold span; omega
  have best {x y : L.Q} (o : W.d x y = V.d (f x) (f y)) :
      P.d r x y ≤ P.d r (s*x) y + P.e :=
    (W.optimal_projection f hh line (lift_best pr o) (a := r) (n := n) hs kr).trans
      (Nat.add_le_add_left le _)
  have red : W.d (s*a) t < W.d a t := by
    by_contra! bad
    have u := W.long_track hh line (show W.slack w C δ < W.proj w r a t by
      exact lt_of_le_of_lt (le.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 100))) big)
    have j := W.d_triangle (s*a) (W.foot w r (s*a)) (W.foot w r t)
    have k := bad.trans (W.d_triangle (s*a) (W.foot w r t) t)
    rw [W.d_symm (W.foot w r t) t] at k
    have v : W.d (W.foot w r (s*a)) (W.foot w r t) ≤ 24*P.e := small
    have q : W.proj w r a t > 100*P.e := big
    rw [W.wheel_shift w n (a := r) hs,W.d_left] at j
    rw [W.wheel_shift w n (a := r) hs] at v
    omega
  obtain ⟨j,k,u⟩ := no_gap_shift z m (s := s) kr red
  have invs : s⁻¹ ∈ wheel w n r := inv_mem hs
  have bound := P.polygon_cap hs small (best z.opt) (best z.cd.opt) (best z.el.opt)
    (le_of_not_gt fun x => j (rotate_bridge h hg eq hh line z.bc x invs))
    (le_of_not_gt fun x => k (rotate_bridge h hg eq hh line z.de x invs))
    (le_of_not_gt fun x => u (rotate_bridge h hg eq hh line z.lt x invs))
    (unique_long pr z m hh line r)
  exact big.not_ge (bound.trans (Nat.mul_le_mul_right P.e (by decide : 91 ≤ 100)))

end
end IU1077.Cap.Filling
