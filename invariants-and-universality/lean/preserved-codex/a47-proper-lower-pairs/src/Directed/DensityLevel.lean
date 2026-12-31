import Directed.SmallTiles
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
variable {T : N M → Real M → Real M}

def controlled (T : N M → Real M → Real M) (f : Fn M) (i n j l : N M) (x : Real M) :=
  viewAt f n i x = Cyl (T i x) n ∧ viewAt f j i x = Cyl (T i x) j ∧
    limited f j i (viewAt f j i x) x (lo (f n)) l

theorem controlledR (g : FamilyD M T) (h : Inside f) (i n j l : N M) :
    Region M (controlled T f i n j l) := by
  intro Γ A _ x
  exact ((viewD h (Num.const _) (Num.const _) x).eq
    (cylD (g (Num.const i) x) (Num.const n))).and
    (((viewD h (Num.const _) (Num.const _) x).eq
      (cylD (g (Num.const i) x) (Num.const j))).and
      (limitedD h (Num.const _) (Num.const _) (viewD h (Num.const _) (Num.const _) x)
        x (Num.const _) (Num.const _)))

theorem controlled_small (ad : AD M) (g : FamilyD M T) (h : Inside f) (a : Fits f k T)
    (v : i < k) (y : n ≤ j) (c : lo (f n) ≤ j) (u : plus (S b₀) l ≤ j)
    (z : ∀ Y, Thin (tile (T i) (Cyl Y n)) (S (plus (S b₀) l))) :
    Thin (controlled T f i n j l) b₀ := by
  apply one_level ad (controlledR g h i n j l) (lo (f n))
  intro X
  by_cases p : ∃ Y, viewAt f n i X = Cyl Y n
  · obtain ⟨Y,r⟩ := p
    have w : lo (Cyl Y n) = n := lo_tab _ _
    apply (limited_budget h a v X c (w.symm ▸ y) u (z Y)).sub
    rintro x ⟨t,e,q,s⟩
    have d : Cyl Y n = Cyl (T i x) n := r.symm.trans ((view_agree t i).trans e)
    have o : Agree (sample (Cyl Y n)) (T i x) (lo (Cyl Y n)) := by
      rw [d]
      exact (sample_mem _).same (own _ _)
    unfold limited at s
    rw [← overlap_move f j i _ t] at s
    exact ⟨t,offered q (w.symm ▸ y) o s⟩
  apply (cheaper (a (plus (S b₀) (lo (f n)))) (le_of_lt (next _))).sub
  rintro x ⟨t,e,_⟩
  exact (p ⟨_,(view_agree t i).trans e⟩).elim

end Predictor

end Directed
