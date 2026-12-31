import MartinLR.Transfer.LeafFair
import MartinLR.Transfer.Histories
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine
def labelAt (J : Journal C (join w X) e) (k i : N M) := nodeAt ((J.board k).V i)

theorem lookup (h : i≤J.last k) (g : j≤J.last k)
    (a : Within (labelAt J k i) ((J.board k).depth j) ((J.board k).left j)) : i=j := by
  rcases total i j with (l|l)|l
  · exact l
  · have b := ((J.known g).2.2.2.2.2 i l).1
    have v := earlier_trans a.2 b
    exact (nlt v (stretch_lt _ (IU823FO.next _))).elim
  have b := ((J.known h).2.2.2.2.2 j l).1
  have v := earlier_trans b a.1
  exact (nlt v (stretch_lt _ (IU823FO.next _))).elim

theorem own (k i : N M) : share J k (labelAt J k i) i = J.amount k i :=
  ite_eq_left ⟨earlier_eq _ _,earlier_eq _ _⟩

theorem other (h : i≤J.last k) (g : j≤J.last k) (l : i≠j) :
    share J k (labelAt J k i) j = 0 :=
  ite_eq_right (fun a => l (lookup J h g a))

theorem collapsed (h : i<J.last k) (D : Real M) :
    valAt J O k (labelAt J k i) D =
      fun T => J.amount k i * O.values (J.board k).idAt D i T := by
  funext T
  let q := J.amount k i * O.values (J.board k).idAt D i T
  have v : sigma (J.last k) (Trials.onlyAt i q) = q := Trials.single q h
  refine Eq.trans ?_ v
  apply sigma_eq (scalar_in (scalar_weight (shareIn J k (labelAt J k i))
    (O.scalar (J.board k).idPC.1 D)) T) (Trials.only_in i q)
  intro j l
  unfold Trials.onlyAt
  split
  · rename_i a
    subst j
    rw [own]
  rename_i a
  rw [other J (le_of_lt h) (le_of_lt l) a]
  grind

theorem terminal (k : N M) (D : Real M) :
    valAt J O k (labelAt J k (J.last k)) D = fun _ => 0 := by
  funext T
  have v : sigma (J.last k) (fun _ => (0:N M)) = 0 := by rw [sum_const]; grind
  refine Eq.trans ?_ v
  apply sigma_eq (scalar_in (scalar_weight (shareIn J k (labelAt J k (J.last k)))
    (O.scalar (J.board k).idPC.1 D)) T) (inside_const _)
  intro j l
  rw [other J (refl _) (le_of_lt l) (Ne.symm (ne_of_lt l))]
  grind

end Visits
end MartinLR.Transfer
