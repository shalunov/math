import Directed.PredictionTail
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

theorem one_level (ad : AD M) (d : Region M D) (m : N M)
    (s : ∀ x, Thin (onBlock D x m) (plus (S b₀) m)) : Thin D b₀ := by
  apply from_closed ad d
  intro W u
  apply closed_small (F:=fun j _ => j = m) (fun n _ => n.eq (Num.const m))
    (fun _ _ _ _ t => t)
  · intro j x t
    subst j
    exact prefix_cut ((s x).sub fun y h => ⟨h.1,u y h.2⟩)
  exact fun _ _ => ⟨m,rfl⟩

theorem tile_ext (F : Real M → Real M) (Y : Real M) (j : N M) (x : Real M) :
    tile F (Cyl Y j) x ↔ Agree Y (F x) j := by
  have a := agreeCyl (sample_mem (Cyl Y j))
  unfold tile
  rw [show lo (Cyl Y j) = j from lo_tab _ _] at *
  exact ⟨fun u i t => (a _ t).trans (u i t),
    fun u i t => (a _ t).symm.trans (u i t)⟩

theorem small_tiles (ad : AD M) (g : MapD F) (a : ∀ Y, AE (fun x => F x ≠ Y))
    (b₀ j : N M) : ∃ n, j ≤ n ∧ ∀ Y, Thin (tile F (Cyl Y n)) b₀ := by
  let P := fun m Y => Thin (tile F (Cyl Y m)) b₀
  have d : ChoiceDef M P := fun m y => thinD (tileD g) (cylD y m) b₀
  have r (m) : Local m (P m) := by
    intro x y l
    unfold P
    rw [cyl_eq l]
    exact id
  have q (m n) (l : m ≤ n) (x) (u : P m x) : P n x :=
    u.sub (fun y v => (tile_ext _ _ _ _).mpr (((tile_ext _ _ _ _).mp v).mono l))
  have h (x) : ∃ m, P m x := by
    obtain ⟨w,s,t⟩ := small_tile ad g (a x) b₀
    exact ⟨lo w,t.sub fun y e i l => (s i l).trans ((tile_ext _ _ _ _).mp e i l)⟩
  obtain ⟨n,v⟩ := bounded_stage d r q h
  exact ⟨plus j n,leP _ _,fun Y => q n _ (leQ _ _) Y (v Y)⟩

end Predictor

end Directed
