import MartinLR.Recovery.Paired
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

theorem scaled_low {α : N M} (u : stretch α p ≤ stretch (pow q) j) (z : j ≤ l) :
    stretch (stretch α (IU823FO.cut l j)) p ≤ stretch (pow q) l := by
  rw [stretch_swap]
  apply ll (stretch_mono _ u)
  rw [←stretch_assoc,Triangle.fill z]
  exact refl _

theorem raw_low (a : GridDef H) (d n q i p : N M) (x r : Real M)
    (t : ∀ u, stretch (actual H d n q i x r u) p ≤ pow q) :
    stretch (raw H d n q i x r) p ≤ stretch (pow q) (pos (strong H) d) := by
  have h := measured_in (fair (pos (strong H) d)) (actualM a d n q i x r)
  unfold raw fairSum
  rw [←sum_scale h,←sum_const (pow q)]
  exact sum_le (scale_in h p) (const_in _) (fun _ _ => t _)

def controlledAt (H : N M → Real M → N M → Fn M) (d n q i p : N M) :=
  stretch (weights H d (S n) q i) p ≤ stretch (pow q) (width (strong H) d)

theorem debt_low (a : GridDef H) (u : j < k) (b : pos (strong H) (plus d k) ≤ l)
    (t : controlledAt H (plus d j) n q i p) :
    stretch (debt H (plus d j) n q i l) p ≤ stretch (pow q) l := by
  have z := (strong_clock a).past _ _ (strictR d u)
  exact scaled_low t (ll (leQ ..) (ll z b))

theorem tally_low (a : GridDef H) (b : pos (strong H) (plus d (ev k)) ≤ l)
    (t : ∀ j, j < k → controlledAt H (plus d (ev j)) n q i (plus (S (S p)) j) ∧
      controlledAt H (plus d (S (ev j))) n q i (plus (S (S p)) j)) :
    stretch (tally H d n q i l (ev k)) p ≤ stretch (pow q) l := by
  have v : Inside (fun j => debt H (plus d j) n q i l) :=
    graph_exists (debtD a ((Num.const d).add (Num.norm (V.root M))) n q i l)
  apply paired_geometric v
  intro j u
  exact ⟨debt_low a (llt (le_of_lt (next _)) (evlt u)) b (t j u).1,
    debt_low a (evlt u) b (t j u).2⟩

end MartinLR.Recovery.Hidden
