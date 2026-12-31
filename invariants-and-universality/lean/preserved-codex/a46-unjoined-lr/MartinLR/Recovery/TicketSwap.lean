import MartinLR.Recovery.TicketPrice
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
open FirstJump.Majorants.Internal.L2 (list)
open RR.Internal.Listing.Lottery.Shift.Energy (patch)

def skip (z : Real M) := join (evenPart z) (oddPart (oddPart z))

theorem skipD {Z : Γ → Real M} (d : RV A Z) : RV A (fun t => skip (Z t)) :=
  (evenD d).join (oddD (oddD d))

theorem skipL (l : Local (ev n) P) : Local (ev (ev n)) (fun z => P (skip z)) := by
  intro x y e
  obtain ⟨u,v⟩ := split_agree e
  exact l _ _ (inter_agree (u.mono (leP ..)) (split_agree v).2)

theorem skip_size (d : Region M P) (l : Local (ev n) P) :
    size (fun z => P (skip z)) (ev (ev n)) = size P (ev (ev n)) := by
  let Q := fun z => P (skip z)
  have r : Region M Q := fun z => d (skipD z)
  have e : rows false Q (ev n) = rows false P (ev n) := by
    funext x
    have u : part false Q x = (fun t => part false P x (oddPart t)) := by
      funext t
      change P (skip (join x t)) = _
      rw [skip,even_join,odd_join]
      rfl
    have a : Region M (part false P x) := partR false d x
    have b := partL false l x
    have z : (fun t => part false P x (oddPart t)) =
        fun t => part false P x (evenPart (turn t)) := by
      funext t
      rw [turn,even_join]
    unfold rows
    rw [u,z,turn_size (P:=fun t => part false P x (evenPart t))
      (fun t => a (evenD t)) (fun _ _ q => b _ _ (split_agree q).1),
      marginal_size a b,ev,size_scale a b]
  rw [pair_mass false r (skipL l) (list (ev n)) rfl,
    pair_mass false d (l.upward (leP ..)) (list (ev n)) rfl,e]

theorem skip_thin (t : Thin P j) : Thin (fun z => P (skip z)) j := by
  obtain ⟨U,b,q⟩ := t
  let T := fun n z => stage U j n (skip z)
  have a : ChoiceDef M T := fun n z => stageD (RV.const _) (Num.const _) n (skipD z)
  have g : nested T := fun e _ => stage_mono e _
  have l (n) : Local (ev n) (stage U j n) := (stageL U j n).upward (leP ..)
  have w (n) : Thin (T n) j := by
    apply clopen_thin (fun z => a (Num.const _) z) (skipL (l n))
    rw [skip_size (stageR _ _ _) (l n)]
    exact clopen_price (stageR _ _ _) ((l n).upward (leP ..)) ⟨U,b,fun _ p => stage_open _ p⟩
  exact (union_price a g (fun _ => (skipL (l _)).overt) w).sub fun _ v => (covered ..).mp (q _ v)

theorem skip_exchange (k : N M) (x y z : Real M) :
    skip (exchange k (join (join x y) z)) =
      join (join x (patch k y (evenPart z))) (oddPart z) := by
  simp only [skip,exchange,even_join,odd_join]
end Triangle
end MartinLR.Recovery
