import MartinLR.Recovery.ProductLaw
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
open RR.Internal.Listing.Lottery.Shift.Energy (patch patch_bit)

def Matches (s : Real M) (k : N M) (g : Real M → Option (N M)) :=
  AE (fun c => ∀ w, g c = some w →
    ∃ y, Move (evenPart c) (oddPart c) y s ∧ w = Cyl y k)

/-- Fresh fair bits follow the selected prefix. A blank contributes no
event. The remaining half of the fresh tape is unused. -/
def Trial (r : Real M) (k : N M) (g : Real M → Option (N M))
    (P : Real M → Prop) (z : Real M) :=
  let c := evenPart z
  ∃ w x, g c = some w ∧ Move (evenPart c) (oddPart c) x r ∧
    P (join x (patch k (sample w) (evenPart (oddPart z))))

theorem patch_sample (k : N M) (x y : Real M) :
    patch k (sample (Cyl x k)) y = patch k x y := by
  apply Real.by_bit
  intro i
  rw [patch_bit,patch_bit]
  split
  · exact (agreeCyl (sample_mem _) i ‹_›).symm
  rfl

theorem patch_pair (k : N M) (x y z : Real M) :
    evenPart (exchange k (join (join x y) z)) = join x (patch k y (evenPart z)) := by
  simp only [exchange,even_join,odd_join]

/-- The price depends on the separation only. There is no dependence
on the prefix length, table size, or location of the blanks. -/
theorem matched_thin (ad : AD M) (h : Separated i r s ∨ Separated i s r)
    (t : Thin P (cap i +ₙ S (S j))) (k : N M) (g : Real M → Option (N M))
    (v : Matches s k g) : Thin (Trial r k g P) j := by
  have a := product_thin (j:=S j) ad h (exchange_thin k (marginal_thin t))
  apply ((marginal_thin (v (S j))).either a).sub
  rintro z ⟨w,x,b,u,d⟩
  apply or_iff_not_imp_left.mpr
  intro e
  obtain ⟨y,q,rfl⟩ := not_not.mp e w b
  refine ⟨x,y,u,q,?_⟩
  rw [patch_sample] at d
  simpa only [patch_pair] using d

theorem uniform_separation (ad : AD M) (a : Strip n r) (b : Strip n s)
    (l : MartinLof x s) (e : r ≠ s) :
    ∃ D, ∀ j (P : Real M → Prop), Thin P (D +ₙ j) →
      ∀ k g, Matches s k g → Thin (Trial r k g P) j := by
  obtain ⟨i,h⟩ := exists_separated a b (.inr l) e
  refine ⟨S (S (cap i)),fun j P u k g v => matched_thin ad h ?_ k g v⟩
  rwa [sp,sp,←ps,←ps] at u
end Triangle
end MartinLR.Recovery
