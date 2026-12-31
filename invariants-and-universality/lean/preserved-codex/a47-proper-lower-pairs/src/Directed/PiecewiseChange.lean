import Directed.FiberBill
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

theorem bill_sumD (a : MapD F) (b : MapD G₀)
    (h : RowsAt F D f R) (g : RowsAt G₀ E g₀ U₀)
    (v : RV A x) (j : Num A q) (m : Num A p) :
    Num A (fun w => totalBill (pathTrack h (x w)) (pathTrack g (x w)) (q w) (q w) (p w)) := by
  apply sigmaD (F:=fun w => bill (pathTrack h (x w)) (pathTrack g (x w))
    (q w) (q w) (pow (p w))) m
  let i := Num.norm (V.last A)
  exact chargeAtD (leftCountD h (a v.up) v.up j.up i) (parentCountD h (a v.up) v.up j.up i)
    (leftCountD g (b v.up) v.up j.up i) (parentCountD g (b v.up) v.up j.up i)
    (stretchD (Num.const _) m.up)

theorem limitedBillR (a : MapD F) (b : MapD G₀)
    (h : RowsAt F D f R) (g : RowsAt G₀ E g₀ U₀) :
    Region M (fun x => LimitedBill (pathTrack h x) (pathTrack g x)) := by
  intro Γ A _ x
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  let v := (Num.norm (V.last A)).up.up.up
  let m := (Num.norm (V.last A.up)).up.up
  let n := (Num.norm (V.last A.up.up)).up
  let j := Num.norm (V.last A.up.up.up)
  exact (n.le j).imp ((bill_sumD a b h g x.up.up.up.up j m).le
    (timesD v (stretchD (Num.const 1) m)))

theorem piece_change (ad : AD M) (a : MapD F) (b : MapD G₀)
    (h : RowsAt F universeSet f R) (g : RowsAt G₀ universeSet g₀ U₀)
    (r : ∀ j, j ≤ f j) (w : ∀ j, j ≤ g₀ j)
    (d : Region M D) (v : ∀ x y, D x → D y → (F x = F y ↔ G₀ x = G₀ y)) :
    AE (fun x => D x → LimitedBill (pathTrack h x) (pathTrack g x)) := by
  obtain ⟨_,_,p,k,u⟩ := restrict_path ad a d h r
  obtain ⟨_,_,q,l,z⟩ := restrict_path ad b d g w
  apply ((u.both z).both (fiber_bill ad a b d p q v k l)).mono
  rintro x ⟨⟨s,t⟩,o⟩ y
  exact (((s y).trans (o y)).trans (t y).symm).2.2

/-- A countable relation between two observations is used through
the pieces on which the observations determine each other. There is
no uniform index shared by all inputs. -/
theorem piecewise_change (ad : AD M) (a : MapD F) (b : MapD G₀)
    (h : RowsAt F universeSet f R) (g : RowsAt G₀ universeSet g₀ U₀)
    (r : ∀ j, j ≤ f j) (w : ∀ j, j ≤ g₀ j)
    {V : N M → Real M → Prop} (d : ChoiceDef M V)
    (v : ∀ i x y, V i x → V i y → (F x = F y ↔ G₀ x = G₀ y)) :
    AE (fun x => (∃ i, V i x) → LimitedBill (pathTrack h x) (pathTrack g x)) := by
  let P := fun i x => V i x → LimitedBill (pathTrack h x) (pathTrack g x)
  have p : ChoiceDef M P := fun i x => (d i x).imp (limitedBillR a b h g x)
  have z (i) : AE (P i) := piece_change ad a b h g r w (chooseR d i) (v i)
  apply (all_fair ad p z).mono
  rintro x u ⟨i,t⟩
  exact u i t

end Predictor

end Directed
