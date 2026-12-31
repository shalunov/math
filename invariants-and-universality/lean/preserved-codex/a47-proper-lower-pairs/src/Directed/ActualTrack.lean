import Directed.TransportBill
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

def actualTrack (h : Inside f) (i : N M) (Y X : Real M) : Track M where
  num := fun j m => overlap f j i (Cyl Y j) X (S m)
  den := fun j m => overlap f j i (Cyl Y j) X m
  numD := fun j m => overlapD h j (Num.const _) (cylD (RV.const _) j) (RV.const _) m.s
  denD := fun j m => overlapD h j (Num.const _) (cylD (RV.const _) j) (RV.const _) m

theorem actualBillD {z₀ : Γ → Real M} (h : Inside f) (g : Inside g₀) (i : Num A p) (k : Num A q)
    (v : RV A y) (b : RV A z) (a : RV A x) (c : RV A z₀) :
    IU823FO.D A (fun w => LimitedBill (actualTrack h (p w) (y w) (x w))
      (actualTrack g (q w) (z w) (z₀ w))) := by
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
  apply sigmaD (F:=fun w => bill (actualTrack h (p w.1.1.1.1) (y w.1.1.1.1) (x w.1.1.1.1))
    (actualTrack g (q w.1.1.1.1) (z w.1.1.1.1) (z₀ w.1.1.1.1))
    (asN M w.2) (asN M w.2) (pow (asN M w.1.1.2))) m
  let l := Num.norm (V.last A.up.up.up.up)
  let r := cylD v.up.up.up.up.up j.up
  let s := cylD b.up.up.up.up.up j.up
  exact chargeAtD (overlapD h j.up i.up.up.up.up.up r a.up.up.up.up.up l.s)
    (overlapD h j.up i.up.up.up.up.up r a.up.up.up.up.up l)
    (overlapD g j.up k.up.up.up.up.up s c.up.up.up.up.up l.s)
    (overlapD g j.up k.up.up.up.up.up s c.up.up.up.up.up l) (stretchD (Num.const _) m.up)

end Predictor

end Directed
