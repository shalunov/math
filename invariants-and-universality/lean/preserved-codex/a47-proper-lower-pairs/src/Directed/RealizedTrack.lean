import Directed.AllLabels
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

def realized (h : RowsAt F D f R) (X : Real M) : Track M where
  num := fun j m => parentCount R f (F X) X j (S m)
  den := parentCount R f (F X) X
  numD := fun j m => parentCountD h (RV.const _) (RV.const _) j m.s
  denD := fun j m => parentCountD h (RV.const _) (RV.const _) j m

theorem charge_complement (a b c d ω : N M) :
    chargeAt b (a+b) d (c+d) ω = chargeAt a (a+b) c (c+d) ω := by
  have z : diff (b*(c+d)) (d*(a+b)) = diff (a*(c+d)) (c*(a+b)) := by
    apply diff_unique
    rcases diff_spec (a*(c+d)) (c*(a+b)) with t|t
    · right;grind
    left;grind
  unfold chargeAt
  rw [z]

theorem realized_bill (h : RowsAt F D f R) (g : RowsAt G₀ E g₀ U₀) (X : Real M)
    (w : m ≤ f j) (v : m ≤ g₀ j) :
    totalBill (realized h X) (realized g X) j j m =
      totalBill (pathTrack h X) (pathTrack g X) j j m := by
  apply sigma_eq (bill_in _ _ _ _ _) (bill_in _ _ _ _ _)
  intro i p
  have a := share_split (rowD h.test j) (h.clopen j (Cyl (F X) j)) (ll (Sle.mpr p) w) X
  have b := share_split (rowD g.test j) (g.clopen j (Cyl (G₀ X) j)) (ll (Sle.mpr p) v) X
  have t : Agree X X i := fun _ _ => rfl
  have c : bit X i = 0 ∨ bit X i = 1 := by unfold IU823FO.bit;split <;> simp
  unfold bill
  change chargeAt (amt _ _ (S i) _) (amt _ _ i _) (amt _ _ (S i) _) (amt _ _ i _) _ =
    chargeAt (share _ _ _ _ _ _) (amt _ _ i _) (share _ _ _ _ _ _) (amt _ _ i _) _
  rcases c with c|c
  · rw [←share_branch (R j) _ _ t c,←share_branch (U₀ j) _ _ t c]
  rw [a,b,←share_branch (R j) _ _ t c,←share_branch (U₀ j) _ _ t c]
  exact charge_complement _ _ _ _ _

theorem realized_change (h : RowsAt F D f R) (g : RowsAt G₀ E g₀ U₀)
    (r : ∀ j, j ≤ f j) (w : ∀ j, j ≤ g₀ j)
    (u : LimitedBill (pathTrack h X) (pathTrack g X)) :
    LimitedBill (realized h X) (realized g X) := by
  obtain ⟨a,t⟩ := u
  refine ⟨a,fun m => ?_⟩
  obtain ⟨n,p⟩ := t m
  refine ⟨plus m n,fun j l => ?_⟩
  have c := ll (leP _ _) l
  rw [realized_bill _ _ _ (ll c (r j)) (ll c (w j))]
  exact p _ (ll (leQ _ _) l)

end Predictor

end Directed
