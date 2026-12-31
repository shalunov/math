import Directed.DegreeChange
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
variable {T : N M → Real M → Real M}

variable {T₀ : N M → Real M → Real M} {h : Inside f} {g : Inside g₀}

def tableTrack (h : Inside f) (i : N M) (Y X : Real M) : Track M where
  num := leftCount (fun j => cell f j i) (span f) Y X
  den := parentCount (fun j => cell f j i) (span f) Y X
  numD := fun j m => sideD h j (Num.const _) (cylD (RV.const _) j) (RV.const _) m 0
  denD := fun j m => overlapD h j (Num.const _) (cylD (RV.const _) j) (RV.const _) m

theorem tableTrackD (h : Inside f) (i : Num A p) (v : RV A y) (a : RV A x)
    {j₀ : Γ → N M} (j : Num A j₀) (m : Num A q) :
    Num A (fun w => (tableTrack h (p w) (y w) (x w)).num (j₀ w) (q w)) ∧
    Num A (fun w => (tableTrack h (p w) (y w) (x w)).den (j₀ w) (q w)) :=
  ⟨sideD h j i (cylD v j) a m 0,overlapD h j i (cylD v j) a m⟩

theorem tableBillD (h : Inside f) (g : Inside g₀) (i : Num A p) (k : Num A q)
    (v : RV A y) (b : RV A z) (a : RV A x) :
    IU823FO.D A (fun w => LimitedBill (tableTrack h (p w) (y w) (x w))
      (tableTrack g (q w) (z w) (x w))) := by
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  let t := (Num.norm (V.last A)).up.up.up
  let m := (Num.norm (V.last A.up)).up.up
  let n := (Num.norm (V.last A.up.up)).up
  let j := Num.norm (V.last A.up.up.up)
  apply IU823FO.D.imp (n.le j)
  apply Num.le _ (timesD t (stretchD (Num.const 1) m))
  apply sigmaD (F:=fun w => bill (tableTrack h (p w.1.1.1.1) (y w.1.1.1.1) (x w.1.1.1.1))
    (tableTrack g (q w.1.1.1.1) (z w.1.1.1.1) (x w.1.1.1.1))
    (asN M w.2) (asN M w.2) (pow (asN M w.1.1.2))) m
  let l := Num.norm (V.last A.up.up.up.up)
  have r := tableTrackD h i.up.up.up.up.up v.up.up.up.up.up a.up.up.up.up.up j.up l
  have s := tableTrackD g k.up.up.up.up.up b.up.up.up.up.up a.up.up.up.up.up j.up l
  exact chargeAtD r.1 r.2 s.1 s.2 (stretchD (Num.const _) m.up)

end Predictor

end Directed
