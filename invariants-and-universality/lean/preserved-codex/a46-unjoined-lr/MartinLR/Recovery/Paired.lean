import MartinLR.Recovery.Aligned
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Rounding FirstJump.Coding.Internal
open FirstJump.Majorants.Internal.L2 (list)
open Listing.Lottery.Shift.Energy (ind ind_mass indM point measured_in)
variable {f g : Fn M} {a e d l p q u v N₀ B : N M}
variable {L Q₀ : Γ → N M}
open Signed
variable {H : N M → Real M → N M → Fn M} {m₀ : N M}

open Listing.Lottery.Shift
variable {h : Real M}

open Listing.Lottery (Coins pile pile_card)
open Listing.Lottery.Grid (digit digit_get digitD draw_design)
open Listing.Lottery.Shift.Energy (Measured Window point_eq point_id pointD)
open FirstJump.Coding.Internal (fair)
variable {φ : Real M → N M} {δ : N M}

def evenTerms (f : Fn M) (i : N M) := f (ev i)
def oddTerms (f : Fn M) (i : N M) := f (S (ev i))

theorem evenTerms_in (h : Inside f) : Inside (evenTerms f) :=
  let t := Num.norm (V.root M)
  graph_exists ((FnV.fixed h).call (t.add t))

theorem oddTerms_in (h : Inside f) : Inside (oddTerms f) :=
  let t := Num.norm (V.root M)
  graph_exists ((FnV.fixed h).call (t.add t).s)

theorem paired (h : Inside f) (k : N M) : accum f (ev k) =
    plus (accum (evenTerms f) k) (accum (oddTerms f) k) := by
  let v := evenTerms_in h
  let u := oddTerms_in h
  apply D.ind (r:=fun j => accum f (ev j) =
    plus (accum (evenTerms f) j) (accum (oddTerms f) j)) _ _ _ k
  · let i := Num.norm (V.root M)
    exact (accumD h (i.add i)).eq ((accumD v i).add (accumD u i))
  · rw [show ev (0:N M) = 0 from p0 _,accum_zero h,accum_zero v,accum_zero u,p0]
  intro i t
  rw [Triangle.twice_next,accum_s h,accum_s h,accum_s v,accum_s u,t]
  unfold evenTerms oddTerms
  rw [add_assoc _ _ (f (ev i)),comm _ (f (ev i)),←add_assoc,add_assoc]

theorem paired_geometric (h : Inside f)
    (z : ∀ i, i < k → stretch (f (ev i)) (plus (S (S p)) i) ≤ B ∧
      stretch (f (S (ev i))) (plus (S (S p)) i) ≤ B) :
    stretch (accum f (ev k)) p ≤ B := by
  rw [paired h]
  have g := sum_mono (geom_finite (m:=k) (evenTerms_in h) (fun i t => (z i t).1))
    (geom_finite (m:=k) (oddTerms_in h) (fun i t => (z i t).2))
  rw [←stretch_add,stretch_s,stretch_s] at g
  apply cancel_stretch (n:=S (S 0))
  rw [stretch_s,stretch_s,stretch_zero,stretch_s,stretch_s,stretch_zero]
  exact g

end MartinLR.Recovery.Hidden
