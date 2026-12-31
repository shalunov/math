import MartinLR.Recovery.Tickets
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
open Listing.Lottery.Shift.Energy (tally_eq pointD)
open FirstJump.Internal.Shifted (pair_mass)

theorem under_size (a : Inside f) (n k : N M) :
    size (Under f n (plus n k)) (ev (plus n k)) ≤ stretch (accum f (pow n)) k := by
  let p := plus n k
  let F := paid f n p
  have t : Matrix M F := paidD a n p
  have h : Matrix M (fun i j => F j i) := fun i j => t j i
  rw [pair_mass true (underR a _ _) (underL f (leP ..)) (list (plus n k)) rfl]
  let y := FirstJump.Internal.Shifted.rows true (Under f n p) p
  have e : (fun i => y (point (list p) i)) =
      fun i => stretch (accum (F i) (pow n)) k := funext (entry_size a n k)
  change accum (fun i => y (point (list p) i)) (pow p) ≤ _
  rw [e,sum_scale (partial_in t (pow n)),exchange t]
  exact stretch_mono _ (sum_le (partial_in h (pow p)) a (fun _ v => column_bound a n p v))

theorem under_price (a : Inside f) (l : n ≤ p)
    (h : stretch (accum f (pow n)) j ≤ stretch (pow n) p) :
    Thin (Under f n p) j := by
  apply clopen_thin (underR a n p) (underL f l)
  obtain ⟨k,rfl⟩ := apart l
  apply ll (stretch_mono j (under_size a n k))
  rw [stretch_swap]
  apply ll (stretch_mono k h)
  have e : plus n (plus (plus n k) k) = ev (plus n k) := by
    rw [ev,comm (plus n k) k,←add_assoc]
  rw [pow,←stretch_assoc,←stretch_assoc,e]
  exact refl _
end MartinLR.Recovery.Hidden
