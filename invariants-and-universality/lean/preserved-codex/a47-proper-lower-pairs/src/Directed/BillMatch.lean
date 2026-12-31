import Directed.PosteriorTrack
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

theorem share_split {A₀ : N M → Real M → Prop} (d : ChoiceDef M A₀)
    (y : Local L (A₀ i)) (l : S m ≤ L) (X : Real M) :
    amt (A₀ i) X m L = share A₀ i X m L 0 + share A₀ i X m L 1 := by
  obtain ⟨Y,a,b⟩ := Exit.bit_split X m 0 (.inl rfl)
  obtain ⟨Z,u,o⟩ := Exit.bit_split X m 1 (.inr rfl)
  rw [share_branch _ _ _ a b,share_branch _ _ _ u o]
  exact Reading.split l a u b o (chooseR d _) y

theorem gap_matches (h : RowsAt F D f R) (g : RowsAt F E f U₀)
    (X : Real M) (w : S m ≤ f j) (ω : N M) :
    bill (pathTrack h X) (pathTrack g X) j j ω m =
      gapAt (R j) (U₀ j) (Cyl (F X) j) (f j) ω X m := by
  change chargeAt (share (R j) (Cyl (F X) j) X m (f j) 0) (amt (R j (Cyl (F X) j)) X m (f j))
    (share (U₀ j) (Cyl (F X) j) X m (f j) 0) (amt (U₀ j (Cyl (F X) j)) X m (f j)) ω = _
  rw [share_split (rowD h.test j) (h.clopen j _) w,share_split (rowD g.test j) (g.clopen j _) w]
  exact charge_tick _ _ _ _ _

theorem variation_matches (h : RowsAt F D f R) (g : RowsAt F E f U₀)
    (X : Real M) (w : m ≤ f j) (ω : N M) :
    variation (R j) (U₀ j) (Cyl (F X) j) (f j) ω X m =
      plus (ev ω) (sigma m (bill (pathTrack h X) (pathTrack g X) j j ω)) := by
  let P := fun n => n ≤ f j → variation (R j) (U₀ j) (Cyl (F X) j) (f j) ω X n =
    plus (ev ω) (sigma n (bill (pathTrack h X) (pathTrack g X) j j ω))
  have a : ChoiceDef M (R j) := rowD h.test j
  have b : ChoiceDef M (U₀ j) := rowD g.test j
  have t := bill_in (pathTrack h X) (pathTrack g X) j j ω
  apply IU823FO.D.ind (r:=P) _ _ _ m w
  · let n := Num.norm (V.root M)
    exact (n.le (Num.const _)).imp
      ((variationD a b (Num.const _) (Num.const _) (Num.const _) (RV.const _) n).eq
       ((Num.const _).add (sigmaD n (FnV.fixed t))))
  · intro _
    rw [variation_zero a b,sigma0 t,p0]
  intro n ih y
  rw [variation_s a b,sigmaS t,ih (ll (le_of_lt (next _)) y),gap_matches h g _ y,add_assoc]

end Predictor

end Directed
