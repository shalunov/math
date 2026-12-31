import MartinLR.Recovery.NearModulus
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

def Moves (R y z : Real M) := Move (evenPart (evenPart R)) (oddPart (evenPart R)) y z

def Assured (o z : Real M) (e g n w k : N M) (R : Real M) :=
  ∀ R' y, Agree R R' k → Moves R' y z → NearFull (fun s => Signal o e g n k R' s y) w

theorem assuredD (o z : Real M) (e g n w : N M) :
    ChoiceDef M (Assured o z e g n w) := by
  intro Γ A K R₀ k R
  apply allR
  apply allR
  let r := (RV.view (V.last A)).up
  let y := RV.view (V.last A.up)
  apply D.imp (agreeD R.up.up r k.up.up)
  apply D.imp (moveD (evenD (evenD r)) (oddD (evenD r)) y (RV.const z))
  apply nearFullD (A:=A.up.up) (P:=fun x s => Signal o e g n (K x.1.1) (view M x.1.2) s (view M x.2))
    (Num.const w)
  exact signalD o e g n k.up.up.up.up.up r.up.up.up (RV.view (V.last A.up.up.up.up))
    y.up.up.up

theorem assured_nested (o z : Real M) (e g n w : N M) : nested (Assured o z e g n w) :=
  fun l _ p T y a b => near_mono (p T y (a.mono l) b) (fun _ s => signal_mono s l)

theorem assured_local (o z : Real M) (e g n w k : N M) : Local k (Assured o z e g n w k) :=
  fun _ _ v u T' y a => u T' y (fun i l => (v i l).trans (a i l))

theorem assure (p : Moves R y z) (v : MartinLof x y)
    (h : NearFull (fun s => Signal o e g n m R s y) w) :
    ∃ k, Assured o z e g n w k R := by
  obtain ⟨k,t⟩ := stable_at p v m
  refine ⟨m +ₙ ev (ev k),fun T y' a u => ?_⟩
  have b : Agree (evenPart R) (evenPart T) (ev k) := (split_agree (a.mono (leQ ..))).1
  have d : Common z m k (evenPart T) (Cyl y m) := (common_local _ _ _ b) ▸ t
  have q : Agree y y' m := same_code (d y' (u k)).symm
  exact near_mono h (fun _ l => signal_extends l (leP ..) (a.mono (leP ..))
    (fun _ _ => rfl) q)

end Triangle
end MartinLR.Recovery
