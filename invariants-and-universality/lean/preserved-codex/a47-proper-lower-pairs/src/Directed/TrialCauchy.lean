import Directed.RealizedCauchy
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

namespace Tensor
open Predictor Product.PrimeRow
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 770000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ : N M}
open FirstJump.Internal.Estimates (Matrix singleton_sum)
open PrefixGap
variable {P₁ P₂ : Track M}

open Energy
variable {C₀ : Coins m}
open RR.Internal.Reading
variable {D₀ : Real M → Prop} {Φ : Real M → Real M} {τ : N M → Real M → N M}
variable {T₁ T₂ : Mirror M} {S₀ : N M → Real M → Real M}

def smooth (h : Inside f) (k : N M) (X : Real M) :=
  ∀ i, i < k → Together (trial h i X) (trial h i X)

theorem trial_togetherD (h : Inside f) (k : N M) :
    ChoiceDef M (fun i x => i < k → Together (trial h i x) (trial h i x)) := by
  intro Γ A I X i x
  apply IU823FO.D.imp (i.lt (Num.const _))
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  let n := (Num.norm (V.last A)).up.up.up.up
  let t := (Num.norm (V.last A.up)).up.up.up
  let r := (Num.norm (V.last A.up.up)).up.up
  let j := (Num.norm (V.last A.up.up.up)).up
  let l := Num.norm (V.last A.up.up.up.up)
  let a := i.up.up.up.up.up
  let b := x.up.up.up.up.up
  exact (r.le j).imp ((r.le l).imp (closeCountsD (wtD h a b j n.s)
    (wtD h a b j n) (wtD h a b l n.s) (wtD h a b l n) t))

theorem smooth_ae (ad : AD M) (a : FamilyD M S₀) (h : Inside f)
    (s : Predictor.Fits f k S₀) : AE (smooth h k) := by
  apply all_fair ad (trial_togetherD h k)
  intro i
  by_cases l : i < k
  · have r : MapD (S₀ i) := fun x => a (Num.const _) x
    let H := raw_row h s l
    have e (j) : j ≤ span f j := leP _ _
    apply ((track_self ad r (univR M) H e).both (fits_eventually ad a h s)).mono
    intro x v _
    exact trial_cauchy h v.2 l (realized_together H e (v.1 trivial))
  exact certain fun _ u => (l u).elim

theorem trial_live (h : Inside f) (i : N M) (X : Real M) :
    ActiveTail (trial h i X) := fun _ => ⟨0,fun _ _ _ _ => wt_pos h _ _ _ _⟩

theorem comparable_trial (h : Inside f) (p : smooth h k X) (q : smooth h k Y)
    (u : i < k) (v : t < k) (w : RecurrentBill (trial h i X) (trial h t Y)) :
    Comparable (trial h i X) (trial h t Y) :=
  ⟨trial_live h _ _,trial_live h _ _,
    regularize (trial_live h _ _) (trial_live h _ _) (p i u) (q t v) w⟩

end Tensor

end Directed
