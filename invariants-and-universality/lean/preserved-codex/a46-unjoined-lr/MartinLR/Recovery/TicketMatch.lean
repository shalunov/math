import MartinLR.Recovery.FiniteBills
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

def SubgraphTrial (r : Real M) (k : N M) (g : Real M → Option (N M))
    (P : Real M → Prop) (z : Real M) :=
  let c := evenPart z
  let u := evenPart (oddPart z)
  let coin := oddPart (oddPart z)
  ∃ w x, g c = some w ∧ Move (evenPart c) (oddPart c) x r ∧
    P (join (join x (patch k (sample w) u)) coin)

theorem uniform_ticket (ad : AD M) (a : Strip n r) (b : Strip n s)
    (l : MartinLof x s) (e : r ≠ s) :
    ∃ D, ∀ j (P : Real M → Prop), Thin P (D +ₙ j) →
      ∀ k g, Matches s k g → Thin (SubgraphTrial r k g P) j := by
  obtain ⟨i,h⟩ := exists_separated a b (.inr l) e
  refine ⟨S (S (cap i)),fun j P t k g v => ?_⟩
  rw [sp,sp,←ps,←ps] at t
  have q := product_thin (j:=S j) ad h (exchange_thin k (skip_thin t))
  apply ((marginal_thin (v (S j))).either q).sub
  rintro z ⟨w,x,b,u,d⟩
  apply or_iff_not_imp_left.mpr
  intro c
  obtain ⟨y,q,rfl⟩ := not_not.mp c w b
  refine ⟨x,y,u,q,?_⟩
  rw [patch_sample] at d
  simpa only [skip_exchange] using d

end Triangle
end MartinLR.Recovery
