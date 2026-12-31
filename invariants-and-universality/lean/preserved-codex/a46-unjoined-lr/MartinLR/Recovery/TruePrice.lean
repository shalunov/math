import MartinLR.Recovery.Accepted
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

variable {E : Real M} {Φ : Real M → M.obj} {A₀ : AddressOrder M} {H : Real M → Prop}
variable {φ : Real M → Real M}
open FirstJump.Majorants.Internal (Event liveD)
open FirstJump.Coding.Internal (v Clock)

def fourBits (M : Model.{u}) := S (S (FirstJump.Internal.Shifted.two M))
def threeBits (M : Model.{u}) := S (FirstJump.Internal.Shifted.two M)

theorem joint_bad (ad : AD M) (a : Region M P) (b : NearFull Q w)
    (t : ∀ R, Q R → Thin (fun s => P (join R s)) (FirstJump.Internal.Shifted.six M)) :
    Thin (fun z => P (join (conditioned w (evenPart z)) (oddPart z))) (fourBits M) := by
  apply from_closed (P:=fun z => P (join (conditioned w (evenPart z)) (oddPart z))) ad (fun z => a ((conditionedD (Num.const w) (evenD z)).join (oddD z)))
  intro W u
  apply closed_sections false
  apply (near_bad b).sub
  intro R v q
  apply v
  apply (t _ q).sub
  intro s h
  simpa only [even_join,odd_join] using u (join R s) h

def TruePrice (E : Real M) (β C₀ : Real M → Real M) (a : Fn M)
    (x z b : Real M) (i n w k m l : N M) :=
  Thin (fun u => ¬Accepted E β C₀ a x z b i n k m l (conditioned w (evenPart u)) (oddPart u))
    (threeBits M)

theorem true_price (ad : AD M) (d : ProjectionData Φ A₀ H E i φ β C₀ τ μ) (q : Clock a)
    (p : NearFull (Success a β C₀ τ μ i x (join z b) o e) w)
    (v : High o e (lo (lo i)) n w (hi i) k m l) :
    TruePrice E β C₀ a x z b i n w k m l := by
  let P := fun u => ¬(Probe o e (lo (lo i)) n k m l
      (join (evenPart u) (conditioned (hi i) (oddPart u))) →
    Accepted E β C₀ a x z b i n k m l (evenPart u) (oddPart u))
  have t : Region M P := fun u =>
    ((probeR o e _ n k m l ((evenD u).join (conditionedD (Num.const _) (oddD u)))).imp
      (acceptedD d q x z b n k m l (evenD u) (oddD u))).neg
  have u (R) (h : Success a β C₀ τ μ i x (join z b) o e R) :
      Thin (fun s => P (join R s)) (FirstJump.Internal.Shifted.six M) := by
    simpa only [P,even_join,odd_join] using good_trial d h n k m l
  have f := high_price v
  have g := joint_bad ad t p u
  apply (g.either (k:=threeBits M) (f.either f)).sub
  intro y h
  apply or_iff_not_imp_right.mpr
  intro s
  simp only [P,even_join,odd_join]
  exact fun r => h (r (not_not.mp (fun a => s (.inl a))))

end Triangle
end MartinLR.Recovery
