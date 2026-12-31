import Directed.RatioTriangle
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800

/-- At observation precision j and source depth m the predictor has
an integer numerator and denominator. -/
structure Track (M : Model.{u}) where
  num : N M → N M → N M
  den : N M → N M → N M
  numD : FirstJump.Internal.Estimates.Matrix num
  denD : FirstJump.Internal.Estimates.Matrix den

def Live (P : Track M) (j m : N M) := ∀ i, i < m → 0 < P.den j i

def ActiveTail (P : Track M) := ∀ m, ∃ n, ∀ j, n ≤ j → Live P j m

def Together (P Q : Track M) :=
  ∀ i t, ∃ n, ∀ j l, n ≤ j → n ≤ l →
    closeCounts (P.num j i) (P.den j i) (Q.num l i) (Q.den l i) t

def bill (P Q : Track M) (j l ω i : N M) :=
  chargeAt (P.num j i) (P.den j i) (Q.num l i) (Q.den l i) ω

def totalBill (P Q : Track M) (j l m : N M) :=
  sigma m (bill P Q j l (pow m))

def LimitedBill (P Q : Track M) :=
  ∃ b, ∀ m, ∃ n, ∀ j, n ≤ j → totalBill P Q j j m ≤ b*pow m

def RecurrentBill (P Q : Track M) :=
  ∃ b, ∀ m n, ∃ j, n ≤ j ∧ totalBill P Q j j m ≤ b*pow m

theorem bill_in (P Q : Track M) (j l ω : N M) : Inside (bill P Q j l ω) :=
  let i := Num.norm (V.root M)
  graph_exists (chargeAtD (P.numD (Num.const j) i) (P.denD (Num.const j) i)
    (Q.numD (Num.const l) i) (Q.denD (Num.const l) i) (Num.const ω))

theorem bill_symm (P Q : Track M) (j l m : N M) : totalBill P Q j l m = totalBill Q P l j m :=
  sigma_eq (bill_in _ _ _ _ _) (bill_in _ _ _ _ _) (fun _ _ => charge_symm _ _ _ _ _)

theorem LimitedBill.symm {P Q : Track M} (h : LimitedBill P Q) : LimitedBill Q P := by
  obtain ⟨b,s⟩ := h
  refine ⟨b,fun m => ?_⟩
  obtain ⟨n,t⟩ := s m
  exact ⟨n,fun j l => by rw [bill_symm];exact t j l⟩

end Predictor

end Directed
