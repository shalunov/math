import MartinLR.Recovery.Observed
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
variable {I J K : Γ → N M} {C : Γ → Real M}

open FirstJump.Coding.Internal (Later finite_later Binary)
variable {o R R' u' r' s' y' : Real M} {e g m : N M} {R₀ T Y : Γ → Real M}

open RR.Internal.Listing.Lottery

theorem near_bad (a : NearFull P w) :
    Thin (fun s => ¬P (conditioned w s)) (FirstJump.Internal.Shifted.six M) := by
  obtain ⟨U,k,b,t⟩ := a.fair
  let T := fun n s => stage U 0 (plus (lo w) n) (conditioned w s)
  have r : ChoiceDef M T := fun n s => stageD (RV.const U) (Num.const _)
    ((Num.const _).add n) (conditionedD (Num.const _) s)
  have l (n) : Local n (T n) := fun _ _ p => stageL _ _ _ _ _ (conditioned_long w p)
  have u : nested T := fun e _ => stage_mono (monoR _ e) _
  have h (n) : Thin (T n) (FirstJump.Internal.Shifted.six M) := by
    apply clopen_thin (fun s => r (Num.const n) s) (l n)
    rw [←power_left]
    apply ll (Grid.scaled_mono (show pow (FirstJump.Internal.Shifted.six M) ≤ hundred M
      from leP ..) _)
    exact cancel_stretch (ll (leP ..) (t n))
  apply (union_price r u (fun n => (l n).overt) h).sub
  intro s v
  obtain ⟨n,g⟩ := (covered ..).mp (not_not.mp (fun e => v (b s e)))
  exact ⟨n,stage_mono (leQ ..) _ g⟩

theorem near_pair (a : Region M P) (b : Local (ev i) P)
    (q : NearFull (fun x => NearFull (fun t => P (join x t)) j) w) :
    Thin (fun z => ¬P (join (conditioned w (evenPart z)) (conditioned j (oddPart z))))
      (FirstJump.Internal.Shifted.five M) := by
  let F := fun z => ¬P (join (conditioned w (evenPart z)) (conditioned j (oddPart z)))
  have t : Region M F := fun z => (a ((conditionedD (Num.const _) (evenD z)).join
    (conditionedD (Num.const _) (oddD z)))).neg
  have l : Local (ev i) F := by
    intro x y e
    obtain ⟨p,v⟩ := split_agree e
    exact (b.neg _ _ (inter_agree (conditioned_agree w p) (conditioned_agree j v)))
  have u : Thin (costly false F (FirstJump.Internal.Shifted.six M))
      (FirstJump.Internal.Shifted.six M) := by
    apply (near_bad q).sub
    intro x g h
    apply g
    apply (near_bad h).sub
    intro y e
    change ¬P (join (conditioned w (evenPart (join x y))) (conditioned j (oddPart (join x y)))) at e
    rwa [even_join,odd_join] at e
  exact finite_upper false t l (costlyR false t _) (costlyL false l _) u
    (fun _ e => not_not.mp e)

end Triangle
end MartinLR.Recovery
