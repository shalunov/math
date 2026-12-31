import MartinLR.Recovery.Calm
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

open Consumer Chart
open FirstJump.Majorants.Internal (Converges quoteD limitD)
open FirstJump.Majorants.Internal.L2 (Band band_side approx approxW Graph grid)
variable {T : Real M → Fn M} {row : Fn M}

variable {Q₁ : Γ → N M}

def serial (H : N M → Real M → N M → Fn M) (x r h z : Real M)
    (d n k l j : N M) := stage H (plus d j) n (depth k) (cutIndex h z k) x r l

def variation (f : Fn M) (j : N M) := distance (f (S j)) (f j)

theorem variation_in (a : Inside f) : Inside (variation f) :=
  dist_in (graph_exists ((FnV.fixed a).call (Num.norm (V.root M)).s)) a

theorem variation_step (a : GridDef H) (b : Gentle H x r h z (plus d j) n p k)
    (u : pos (strong H) (plus d (S j)) ≤ l) :
    stretch (variation (serial H x r h z d n k l) j) p ≤ stretch (pow (depth k)) l := by
  have e := (strong_clock a).advance (plus d j)
  rw [ps,e] at u
  have v := scaled_low (α:=change H (plus d j) n k x r h z)
    (q:=depth k) (p:=p) (j:=pos (strong H) (S (plus d j))) b (l:=l) (by rwa [e])
  obtain ⟨t,rfl⟩ := apart u
  unfold variation serial stage
  unfold change at v
  rw [ps,e,Exit.cut_plus,add_assoc (pos (strong H) (plus d j)),Exit.cut_plus,
    stretch_assoc (raw ..)]
  rw [e,Exit.cut_plus,stretch_dist,add_assoc] at v
  exact v

theorem variation_sum {t : N M} (a : GridDef H)
    (b : ∀ j, j < i → Calm H x r h z d n (S (S p)) j k)
    (e : pos (strong H) (plus d (ev i)) ≤ t) :
    stretch (distance (serial H x r h z d n k t (ev i))
      (serial H x r h z d n k t 0)) p ≤ stretch (pow (depth k)) t := by
  let f := serial H x r h z d n k t
  have v : Inside f := graph_exists
    (stageD a ((Num.const d).add (Num.norm (V.root M))) n (depth k) (cutIndex h z k) x r t)
  have u := variation_in v
  apply ll (stretch_mono _ (sum_chain v u (k:=ev i) (fun j _ => refl _)))
  apply paired_geometric u
  intro j l
  have c := evlt l
  exact ⟨variation_step a (b _ l).1 (ll (position_le (strong_clock a)
    (monoR _ (le_of_lt c))) e), variation_step a (b _ l).2
      (ll (position_le (strong_clock a) (monoR _ (Sle.mpr c))) e)⟩

end MartinLR.Recovery.Hidden
