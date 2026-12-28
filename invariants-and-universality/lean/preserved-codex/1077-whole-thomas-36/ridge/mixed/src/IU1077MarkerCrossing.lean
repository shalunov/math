import IU1077MarkerRigid
import IU1077MarkerProfiles
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {δ : ℕ} (hh : W.FourPoint δ)
include hh

theorem cross_mark {w : G} {C M : ℕ} (line : W.LinearAxis w C)
    (m : W.slack w C δ ≤ M)
    {a b x y : G} (l : 100*M < W.proj w a a b)
    (h : W.d a b ≤ W.proj w a a b + 4*M)
    (p : W.proj w a a x ≤ 2*M) (q : W.proj w a b y ≤ M) :
    W.d x a + W.d a b + W.d b y ≤ W.d x y + 20*M := by
  have t : W.proj w a a b ≤ W.proj w a a x + W.proj w a x b := W.d_triangle ..
  have u : W.proj w a x b ≤ W.proj w a x y + W.proj w a b y := by
    unfold proj
    rw [W.d_symm (W.foot w a b) (W.foot w a y)]
    exact W.d_triangle ..
  have g := W.long_track hh line (a := a) (x := x) (y := y) (by omega)
  have e := W.long_track hh line (a := a) (x := a) (y := b) (by omega)
  have v := W.d_triangle x (W.foot w a x) a
  rw [W.d_symm (W.foot w a x) a] at v
  have r := W.d_triangle b (W.foot w a y) y
  rw [W.d_symm (W.foot w a y) y] at r
  have s := W.d_triangle b (W.foot w a b) (W.foot w a y)
  have p' := p
  have q' := q
  rw [proj,W.foot_base] at p'
  unfold proj at q'
  omega

end
end IU1077.Alphabet
