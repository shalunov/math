import MartinLR.Recovery.ObservationName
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

/-- Exact loss for conditioning an arbitrary thin event on a prefix. -/
theorem conditional_price (w : N M) (b : Thin P (plus j (lo w))) :
    Thin (fun s => P (conditioned w s)) j := by
  obtain ⟨U,t,g⟩ := b
  let L := plus j (lo w)
  let T := fun n s => stage U L (plus (lo w) n) (conditioned w s)
  have d : ChoiceDef M T := fun n s =>
    stageD (RV.const _) (Num.const _) ((Num.const _).add n) (conditionedD (Num.const _) s)
  have l (n) : Local n (T n) := fun _ _ p => stageL _ _ _ _ _ (conditioned_long w p)
  have v : nested T := fun e _ => stage_mono (monoR _ e) _
  have f (n) : Thin (T n) j := by
    let r := plus (lo w) n
    let Q := stage U L r
    have q : Region M Q := stageR _ _ _
    have y : Thin Q L := ⟨U,t,fun _ p => stage_open _ p⟩
    apply clopen_thin (fun s => d (Num.const n) s) (l n)
    change stretch (size (fun s => Q (conditioned w s)) n) j ≤ _
    rw [←conditioned_count w n q]
    apply cancel_stretch (n:=lo w)
    rw [←stretch_assoc,pow,←stretch_assoc 1 n,comm n]
    have a := size_mono (blockR q (sample w) (lo w)) q r (fun _ h => h.2)
    exact ll (stretch_mono L a) (clopen_price q (stageL _ _ _) y)
  apply (union_price d v (fun n => (l n).overt) f).sub
  intro z p
  obtain ⟨n,h⟩ := (covered ..).mp (g _ p)
  exact ⟨n,stage_mono (leQ ..) _ h⟩

theorem conditional_ae (w : N M) (b : AE P) :
    AE (fun s => P (conditioned w s)) :=
  fun _ => conditional_price w (b _)

end Triangle
end MartinLR.Recovery
