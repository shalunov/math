import Directed.BillMatch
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
variable {t₀ t₁ : Γ → N M}

def boundFactor (e : N M) := pow e * pow e * 2

theorem bound_identity (e ω : N M) : testLevel ω e = boundFactor e * ω := by
  unfold testLevel boundFactor ev
  rw [plus_eq];grind

def excessive (h : RowsAt F D f R) (g : RowsAt F E f U₀) (e m j : N M) (x : Real M) :=
  R j (Cyl (F x) j) x ∧ U₀ j (Cyl (F x) j) x ∧
    boundFactor e * pow m < totalBill (pathTrack h x) (pathTrack g x) j j m

theorem excessiveD (a : MapD F) (h : RowsAt F D f R) (g : RowsAt F E f U₀)
    (e : N M) (m : Num A p) (j : Num A q) (v : RV A x) :
    IU823FO.D A (fun w => excessive h g e (p w) (q w) (x w)) := by
  let t := cylD (a v) j
  apply IU823FO.D.and (h.test j t v)
  apply IU823FO.D.and (g.test j t v)
  apply Num.lt (timesD (Num.const _) (stretchD (Num.const 1) m))
  apply sigmaD (F:=fun w => bill (pathTrack h (x w)) (pathTrack g (x w))
    (q w) (q w) (pow (p w))) m
  let i := Num.norm (V.last A)
  exact chargeAtD (leftCountD h (a v.up) v.up j.up i) (parentCountD h (a v.up) v.up j.up i)
    (leftCountD g (a v.up) v.up j.up i) (parentCountD g (a v.up) v.up j.up i)
    (stretchD (Num.const _) m.up)

theorem excessive_thin (h : RowsAt F D f R) (g : RowsAt F E f U₀)
    (w : m ≤ f j) (e : N M) : Thin (excessive h g (S e) m j) e := by
  apply (change_estimate (rowD h.test j) (rowD g.test j) (h.clopen j) (g.clopen j)
    (h.disjoint j) (g.disjoint j) w (pow_pos m) e).sub
  rintro x ⟨s,t,r⟩
  refine ⟨_,s,t,?_⟩
  rw [variation_matches h g _ w,bound_identity]
  exact ll (le_of_lt r) (leQ _ _)

def excessTail (h : RowsAt F D f R) (g : RowsAt F E f U₀) (e m : N M) (x : Real M) :=
  ∃ n, ∀ j, n ≤ j → excessive h g e m j x

theorem tailDef (a : MapD F) (h : RowsAt F D f R) (g : RowsAt F E f U₀)
    (e : N M) : ChoiceDef M (excessTail h g e) := by
  intro Γ A _ _ m x
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  let n := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact (n.le j).imp (excessiveD a h g e m.up.up j x.up.up)

end Predictor

end Directed
