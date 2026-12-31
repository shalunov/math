import Directed.PrefixAction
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
variable {D₀ E R₀ S₀ : Real M → Prop} {L r : N M}
variable {R : N M → N M → Real M → Prop} {P₀ : N M → Prop} {Q₀ : N M → N M → Prop}
variable {G₀ : Real M → Real M} {g₀ : Fn M} {U₀ : N M → N M → Real M → Prop}

variable {φ : Real M → Real M}

theorem pull_bill (a : PrefixAction φ) (t : MapD G₀) (d : Region M E)
    (g : RowsAt G₀ E g₀ U₀) (P : Track M) (X : Real M) (v : m ≤ g₀ j) :
    totalBill P (realized (pull_rows a t d g) X) j j m =
      totalBill P (realized g (φ X)) j j m := by
  apply sigma_eq (bill_in _ _ _ _ _) (bill_in _ _ _ _ _)
  intro i l
  let z := Cyl (G₀ (φ X)) j
  have c : Region M (U₀ j z) := chooseR (rowD g.test j) z
  let A₀ := fun (b : N M) => amt (fun x => U₀ j z (φ x)) X b (g₀ j)
  change chargeAt (P.num j i) (P.den j i) (A₀ (S i)) (A₀ i) _ = _
  unfold A₀
  rw [pull_mass a c (g.clopen j z) (ll (Sle.mpr l) v),
    pull_mass a c (g.clopen j z) (ll (le_of_lt l) v)]
  rfl

theorem transport_change (ad : AD M) (a : PrefixAction φ) (u : MapD F) (t : MapD G₀)
    (h : RowsAt F universeSet f R) (g : RowsAt G₀ universeSet g₀ U₀)
    (r : ∀ j, j ≤ f j) (w : ∀ j, j ≤ g₀ j) :
    AE (fun x => degree (F x) = degree (G₀ (φ x)) →
      LimitedBill (realized h x) (realized g (φ x))) := by
  let c := pull_rows a t (univR M) g
  have p := degree_change (G₀:=fun x => G₀ (φ x)) ad u (fun x => t (a.field x)) h c r w
  apply p.mono
  intro x y e
  obtain ⟨b,o⟩ := realized_change h c r w (y e)
  refine ⟨b,fun m => ?_⟩
  obtain ⟨n,q⟩ := o m
  refine ⟨plus n m,fun j s => ?_⟩
  rw [←pull_bill a t (univR M) g _ _ (ll (leQ _ _) (ll s (w j)))]
  exact q _ (ll (leP _ _) s)

end Predictor

end Directed
