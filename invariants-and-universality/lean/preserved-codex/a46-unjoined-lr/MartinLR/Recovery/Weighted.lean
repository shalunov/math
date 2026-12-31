import MartinLR.Recovery.TicketSwap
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

open RR.Internal.Reading
open RR.Internal.Listing.Lottery.Shift.Energy (patch)

def WeightedTrial (r : Real M) (k : N M) (g : Real M → Option (N M))
    (f : Fn M) (n p : N M) (z : Real M) :=
  let c := evenPart z
  let u := evenPart (oddPart z)
  let coin := oddPart (oddPart z)
  ∃ w x, g c = some w ∧ Move (evenPart c) (oddPart c) x r ∧
    Hidden.address p coin < f (Hidden.address n (join x (patch k (sample w) u)))

theorem weighted_thin (ad : AD M) (h : Separated i r s ∨ Separated i s r)
    (a : Inside f) (l : n ≤ p)
    (t : stretch (accum f (pow n)) (cap i +ₙ S (S j)) ≤ stretch (pow n) p)
    (k : N M) (g : Real M → Option (N M)) (v : Matches s k g) :
    Thin (WeightedTrial r k g f n p) j := by
  have u := Hidden.under_price a l t
  have q := product_thin (j:=S j) ad h (exchange_thin k (skip_thin u))
  apply ((marginal_thin (v (S j))).either q).sub
  rintro z ⟨w,x,b,u,d⟩
  apply or_iff_not_imp_left.mpr
  intro e
  obtain ⟨y,q,rfl⟩ := not_not.mp e w b
  refine ⟨x,y,u,q,?_⟩
  rw [patch_sample] at d
  simpa only [skip_exchange,Hidden.Under,odd_join,even_join] using d

theorem weighted_separation (ad : AD M) (a : Strip i r) (b : Strip i s)
    (l : MartinLof x s) (e : r ≠ s) :
    ∃ D, ∀ j n p (f : Fn M), Inside f → n ≤ p →
      stretch (accum f (pow n)) (D +ₙ j) ≤ stretch (pow n) p →
      ∀ k g, Matches s k g → Thin (WeightedTrial r k g f n p) j := by
  obtain ⟨u,h⟩ := exists_separated a b (.inr l) e
  refine ⟨S (S (cap u)),fun j n p f d q t k g v => weighted_thin ad h d q ?_ k g v⟩
  rwa [sp,sp,←ps,←ps] at t
end Triangle
end MartinLR.Recovery
