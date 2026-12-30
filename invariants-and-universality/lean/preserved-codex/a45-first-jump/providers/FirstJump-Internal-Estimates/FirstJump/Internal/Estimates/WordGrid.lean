import FirstJump.Internal.Estimates.GridPrice
import FirstJump.Majorants.ReceiverGrid
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Coding.Internal RR.Internal.Reading
variable {H : N M → Real M → N M → Fn M}
variable {T Z : Real M → Real M} {t : Frame M} {q : Selector M}
  {n d k : N M} {x : Real M} {a : Dyad M}
open FirstJump.Scalar.Internal FirstJump.Majorants.Internal
variable {G : Real M → Fn M} {β : Real M → Real M} {row lev : Fn M}
  {E X Y W : Real M} {ℓ : N M}
open RR.Internal RR.Internal.Cubical

variable {B U m : N M}
def wordIndex (cm : Coins B) (cu : Coins U) (i j : N M) :=
  Grid.digit (fair (plus cm.width cu.width)) (join (point cm i) (point cu j))

theorem word_address (cm : Coins B) (cu : Coins U) (e : cm.width = cu.width) :
    Address B U (pow (plus cm.width cu.width)) (wordIndex cm cu) := by
  refine ⟨fun i j => Grid.digitD _ ((pointD cm i).join (pointD cu j)),
    fun _ _ _ _ => (Grid.digit_get _ _).1,?_⟩
  intro i j k l a b c d h
  unfold wordIndex at h
  let f := fair (plus cm.width cu.width)
  have s := (Grid.digit_get f (join (point cm i) (point cu j))).2
  have z := (Grid.digit_get f (join (point cm k) (point cu l))).2
  rw [show Grid.digit f _ = Grid.digit f _ from h] at s
  have w : Agree (join (point cm i) (point cu j)) (join (point cm k) (point cu l))
      (plus cm.width cu.width) := agreeCyl (by
    change InCyl _ (Cyl _ f.width)
    rw [←s,z];exact IU821FO.own _ _)
  rw [←e] at w
  obtain ⟨u,v⟩ := agree_parts (n:=cm.width) w
  exact ⟨point_injective cm a c u,point_injective cu b d (by rw [←e];exact v)⟩

theorem fiber_bound (s : ∀ x, Majorants.Internal.Family E lev (β x) (G x))
    (row : Fn M) (z y : Real M) (n : N M) (l : d ≤ m) :
    stretch (size (Fiber E (β z) (Chart.record (G z)) (row n) d y) d) m ≤
    stretch (S (L2.grid G row n z m (Grid.digit (fair m) y))) d := by
  have e := L2.grid_fiber s row n z y l
  have t := slot_spec (j:=m) (i:=Cyl y m) ⟨y,rfl⟩
  rw [(Grid.digit_iff (fair m) t.1 y).mpr t.2.symm]
  exact e.2

end FirstJump.Internal.Estimates
