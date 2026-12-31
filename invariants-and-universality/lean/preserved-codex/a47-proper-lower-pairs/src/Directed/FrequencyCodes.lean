import Directed.PointFrequency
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

theorem leftCountD (h : RowsAt F D f R) (u : RV A y) (a : RV A x)
    (j : Num A p) (m : Num A q) :
    Num A (fun w => leftCount R f (y w) (x w) (p w) (q w)) := by
  apply measureD (P:=fun w => onBlock (fun z => bit z (q w) = 0 ∧
    R (p w) (Cyl (y w) (p w)) z) (x w) (q w)) ((FnV.fixed h.level).call j)
  let z := RV.view (V.last A.up)
  exact (agreeD a.up.up z m.up.up).and
    (((bitD z m.up.up).eq (Num.const 0)).and (h.test j.up.up (cylD u j).up.up z))

theorem parentCountD (h : RowsAt F D f R) (u : RV A y) (a : RV A x)
    (j : Num A p) (m : Num A q) :
    Num A (fun w => parentCount R f (y w) (x w) (p w) (q w)) := by
  apply measureD (P:=fun w => onBlock (R (p w) (Cyl (y w) (p w))) (x w) (q w))
    ((FnV.fixed h.level).call j)
  let z := RV.view (V.last A.up)
  exact (agreeD a.up.up z m.up.up).and (h.test j.up.up (cylD u j).up.up z)

theorem closeCountsD {t₂ : Γ → N M} (a : Num A p) (b : Num A q) (c : Num A t₀)
    (d : Num A t₁) (e : Num A t₂) :
    IU823FO.D A (fun w => closeCounts (p w) (q w) (t₀ w) (t₁ w) (t₂ w)) :=
  (timesD e (diffD (timesD a d) (timesD c b))).le (timesD b d)

theorem sideAgreementD (h : RowsAt F D f R) (g : RowsAt G₀ D g₀ U₀) (u : RV A y) (v : RV A z)
    (a : RV A x) (m : Num A p) (b : Num A q) :
    IU823FO.D A (fun w => sideAgreement R f (y w) U₀ g₀ (z w) (x w) (p w) (q w)) := by
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  let n := (Num.norm (V.last A)).up.up
  let j := (Num.norm (V.last A.up)).up
  let l := Num.norm (V.last A.up.up)
  exact (n.le j).imp ((n.le l).imp (closeCountsD
    (leftCountD h u.up.up.up a.up.up.up j m.up.up.up)
    (parentCountD h u.up.up.up a.up.up.up j m.up.up.up)
    (leftCountD g v.up.up.up a.up.up.up l m.up.up.up)
    (parentCountD g v.up.up.up a.up.up.up l m.up.up.up) b.up.up.up))

theorem side_agreement (ad : AD M) (a : MapD F) (b : MapD G₀)
    (d : Region M D) (h : RowsAt F D f R) (g : RowsAt G₀ D g₀ U₀)
    (v : ∀ x y, D x → D y → (F x = F y ↔ G₀ x = G₀ y))
    (r : ∀ j, j ≤ f j) (w : ∀ j, j ≤ g₀ j) :
    AE (fun x => D x → ∀ m β, sideAgreement R f (F x) U₀ g₀ (G₀ x) x m β) := by
  let C := fun i x => D x → Agree (sample (lo i)) x (lo (lo i)) →
    sideAgreement R f (F x) U₀ g₀ (G₀ x) x (lo (lo i)) (hi i)
  have t : ChoiceDef M C := fun i x => (d x).imp ((agreeD (sampleD i.lo) x i.lo.lo).imp
    (sideAgreementD h g (a x) (b x) x i.lo.lo i.hi))
  have o (i) : AE (C i) := frequency_at ad a b d h g v r w _ _ _
  apply (all_fair ad t o).mono
  intro x u s m β
  have e := u (cp (Cyl x m) β) s
  rw [lo_cp,hi_cp,show lo (Cyl x m) = m from lo_tab _ _] at e
  exact e (fun i l => (agreeCyl (sample_mem (Cyl x m)) i l).symm)

end Predictor

end Directed
