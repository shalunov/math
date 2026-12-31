import MartinLR.Transfer.JointRegister
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 370000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy

namespace Register
variable {K : Real M} {U W : N M → Prop} {i j r k l m n h y : N M} {f b g o : Fn M}

open CDF.Kernel
variable {T T' Y R X Z : Real M} {I J : Γ → N M} {X' Y' : Γ → Real M}

open Visits.Binary
variable {p d a t : N M}

def reread (K : Real M) (U : N M → Prop) (n m p d : N M) (c : Coins k) (i : N M) :=
  valPair K U n m p d (Energy.point c i)

def overwrite (K : Real M) (U : N M → Prop) (n m p d : N M) (c : Coins k) (a i : N M) :=
  Grid.digit c (assign K U n m p d a (Energy.point c i))

def history (K : Real M) (U : N M → Prop) (n m p d : N M) (c : Coins k) :=
  overwrite K U n m p d c 0

theorem historyIn (K : Real M) (e : LocalPred M U) (n m p d : N M) (c : Coins k) :
    Inside (history K U n m p d c) :=
  graph_exists (Grid.digitD c (assignD K e n m p d (Num.const _) (pointD c (Num.norm (V.root M)))))

theorem changed (K : Real M) (e : LocalPred M U) (n m p d : N M) (c : Coins k) (a i : N M) :
    off U n m p d (Energy.point c i) (Energy.point c (overwrite K U n m p d c a i)) c.width := by
  intro j b t
  exact (assign_off K e n m p d a _ c.width j b t).trans (point_eq c _ j b).symm

theorem fixedHistory (K : Real M) (e : LocalPred M U) (n m p d : N M) (c : Coins k) (a i : N M) :
    history K U n m p d c (overwrite K U n m p d c a i)=history K U n m p d c i := by
  let X := assign K U n m p d 0 (Energy.point c i)
  let h := Grid.digit c X
  have l : h<k := (Grid.digit_get c X).1
  apply (Grid.draw_design l _).mpr
  intro j b
  exact (point_eq c X j b).trans (assign_same K e (changed K e n m p d c a i) 0 j b)

theorem joint_free (v : Full K) (e : LocalPred M U) (g : ¬U 0) {c : Coins k}
    (u : cp n m≤c.width) (q : cp 0 (p+d)≤c.width) (h : N M) :
    Mesh.Trial.Free (fun y => history K U n m p d c y=h) k (pow d*Mesh.count m (tally U n))
      (reread K U n m p d c) (overwrite K U n m p d c) := by
  refine ⟨graph_exists (valD K e _ _ _ _ (pointD c (Num.norm (V.root M)))),
    fun a i => Grid.digitD c (assignD K e _ _ _ _ a (pointD c i)),
    fun _ _ _ => val_bound _ _ _ _ _ _ _,fun a i _ _ t =>
      ⟨(fixedHistory K e n m p d c a i).trans t,(Grid.digit_get _ _).1⟩,?_,?_⟩
  · exact fun a i b _ _ => (val_local v e u q (point_eq c _)).trans (val_assign v e g b _ _)
  intro a i _ b _
  apply (Grid.draw_design b _).mpr
  intro j l
  by_cases h : field U n m p d j
  · exact (val_restore v e h (Energy.point c i) _).symm
  exact (changed K e n m p d c a i _ l h).trans (assign_off K e n m p d _ _ c.width _ l h)

end Register
end MartinLR.Transfer
