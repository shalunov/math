import Directed.Posterior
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

def Compatible (f : Fn M) (R : N M → N M → Real M → Prop) (Y : Real M)
    (g : Fn M) (U₀ : N M → N M → Real M → Prop) (Z : Real M) (E : Real M → Prop)
    (β : N M) :=
  ∀ α γ : N M, β < α+γ → Often (supports f R E α β) Y →
    ¬Often (supports g U₀ (fun x => ¬E x) γ β) Z

theorem thresholdD (h : RowsAt F D f R) (u : Region M E)
    (a : Num A p) (b : Num A q) (y : RV A x) {l : Γ → N M} (v : Num A l) :
    IU823FO.D A (fun z => supports f R E (p z) (q z) (l z) (Cyl (x z) (l z))) := by
  let t := (FnV.fixed h.level).call v
  let w := RV.view (V.last A.up)
  have z := h.test v.up.up (cylD y v).up.up w
  exact (timesD a (measureD (P:=fun z => R (l z) (Cyl (x z) (l z))) t z)).le
    (timesD b (measureD (P:=fun z => meet (R (l z) (Cyl (x z) (l z))) E) t (z.and (u w))))

theorem frequentD (h : RowsAt F D f R) (u : Region M E)
    (a : Num A p) (b : Num A q) (y : RV A x) :
    IU823FO.D A (fun z => Often (supports f R E (p z) (q z)) (x z)) := by
  apply IU823FO.D.allN
  apply IU823FO.D.exN
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  apply IU823FO.D.and (i.le j)
  exact thresholdD h u a.up.up b.up.up y.up.up j

theorem compatible (ad : AD M) (a : MapD F) (b : MapD G₀)
    (d : Region M D) (h : RowsAt F D f R) (g : RowsAt G₀ D g₀ U₀)
    (v : ∀ x y, D x → D y → (F x = F y ↔ G₀ x = G₀ y))
    (u : Region M E) (r : ∀ j, Local (f j) E) (w : ∀ j, Local (g₀ j) E) (β : N M) :
    AE (fun x => D x → Compatible f R (F x) g₀ U₀ (G₀ x) E β) := by
  let C := fun i x => D x → β < lo i + hi i →
    Often (supports f R E (lo i) β) (F x) →
    ¬Often (supports g₀ U₀ (fun x => ¬E x) (hi i) β) (G₀ x)
  have z : Region M (fun x => ¬E x) := fun x => (u x).neg
  have c : ChoiceDef M C := fun i x => (d x).imp (((Num.const β).lt (i.lo.add i.hi)).imp
    ((frequentD h u i.lo (Num.const _) (a x)).imp
      (frequentD g z i.hi (Num.const _) (b x)).neg))
  have t (i) : AE (C i) := by
    by_cases l : β < lo i + hi i
    · exact (incompatible ad a b d h g v u r w l).mono fun _ y t _ p q => y ⟨t,p,q⟩
    exact (random_ae (sample i)).mono fun _ _ _ k => (l k).elim
  apply (all_fair ad c t).mono
  intro x l t α γ
  simpa only [C,lo_cp,hi_cp] using l (cp α γ) t

end Predictor

end Directed
