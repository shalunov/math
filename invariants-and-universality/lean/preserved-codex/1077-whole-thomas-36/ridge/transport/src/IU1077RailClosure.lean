import IU1077RailTrim
import IU1077RailGaps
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

variable {V : Alphabet E} (pr : W.Projects V f)
include pr hh he l
theorem close_lift {K : ℕ} {p a b c d e j z : G}
    (h : A.Detour V f K p a b c d e j z)
    (min : A.Shortest V f K p (W.d a b + W.d c d + W.d e j) (W.d a z)) :
    a = z := by
  let S := A.turns hh (A.ready l)
  by_contra ne
  have sub : ({t} : Set G) ⊆ S.R 1 := singleton_subset_iff.mpr (by
    change t ∈ wheel t 1 1
    rw [wheel,pow_one,map_one]; exact mem_zpowers _)
  have k : a⁻¹*z ∈ normalClosure ({t} : Set G) := by
    rw [← he,MonoidHom.mem_ker,map_mul,map_inv,h.close,inv_mul_cancel]
  obtain ⟨r,s,hs,big,small⟩ := S.cut_between W (A.turns_local hh (A.ready l)) _ sub k ne
  have hw : s ∈ wheel t 1 r := hs
  have ks := wheel_killed f he hw
  have best {x y : G} (o : W.d x y = V.d (f x) (f y)) :
      S.d r x y ≤ S.d r (s*x) y + S.e := A.optimal hh (lift_best pr o s ks) hw
  have high : 100*S.e < S.d r a z := by
    change A.threshold B < S.d r a z at big
    change 100*(20*A.D) < S.d r a z
    unfold threshold at big
    omega
  have red : W.d (s*a) z < W.d a z := by
    by_contra! bad
    have v : S.d r a z ≤ S.d r (s*a) z + S.e := A.optimal hh bad hw
    omega
  obtain ⟨u,v,w⟩ := A.no_gap_shift h min ks red
  have iv : s⁻¹ ∈ wheel t 1 r := inv_mem hw
  have bound := S.polygon_cap hs small (best h.opt) (best h.cd.opt) (best h.el.opt)
    (le_of_not_gt fun g => u (A.gap_turn hh h.bc g iv))
    (le_of_not_gt fun g => v (A.gap_turn hh h.de g iv))
    (le_of_not_gt fun g => w (A.gap_turn hh h.lt g iv))
    (A.unique_long pr h min hh r)
  omega

end
end IU1077.Spin.Marking
