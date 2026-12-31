import MartinLR.Recovery.Probe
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

open FirstJump
variable {β C₀ τ μ : Real M → Real M}

def Failure (o : Real M) (e g n w i k m l : N M) (z : Real M) :=
  ¬Probe o e g n k m l (join (conditioned w (evenPart z)) (conditioned i (oddPart z)))

theorem failureR (o : Real M) (e g n w i k m l : N M) :
    Region M (Failure o e g n w i k m l) :=
  fun z => (probeR o e g n k m l ((conditionedD (Num.const _) (evenD z)).join
    (conditionedD (Num.const _) (oddD z)))).neg

theorem failureL (o : Real M) (e g n w i k m l : N M) :
    Local (ev (useBits k m)) (Failure o e g n w i k m l) :=
  fun _ _ h => (probeL o e g n k m l).neg _ _
    (inter_agree (conditioned_agree w (split_agree h).1)
      (conditioned_agree i (split_agree h).2))

def High (o : Real M) (e g n w i k m l : N M) :=
  stretch (size (Failure o e g n w i k m l) (ev (useBits k m)))
    (FirstJump.Internal.Shifted.five M) ≤ pow (ev (useBits k m))

theorem high_price (u : High o e g n w i k m l) :
    Thin (Failure o e g n w i k m l) (FirstJump.Internal.Shifted.five M) :=
  clopen_thin (failureR o e g n w i k m l) (failureL o e g n w i k m l) u

theorem high_table (p : NearFull (Success a β C₀ τ μ i x (join z b) o e) w)
    (n : N M) :
    ∃ k m l, Correct z k (table m l) ∧ High o e (lo (lo i)) n w (hi i) k m l := by
  obtain ⟨k,m,l,u,v⟩ := high_observation p n
  have q := near_pair (probeR o e (lo (lo i)) n k m l) (probeL o e (lo (lo i)) n k m l)
    (j:=hi i) (near_mono v (fun _ h => observed_probe u h))
  exact ⟨k,m,l,u,clopen_price (failureR o e _ n w _ k m l)
    (failureL o e _ n w _ k m l) q⟩

end Triangle
end MartinLR.Recovery
