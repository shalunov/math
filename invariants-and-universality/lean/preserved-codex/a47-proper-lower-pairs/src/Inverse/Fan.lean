import Inverse.Base
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

def Three (M : Model.{u}) (F : Real M → Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M}, RV A x → RV A y → RV A z →
    D A (fun w => F (x w) (y w) (z w))

variable {F : Real M → Real M → Real M → Prop}

def fan (F : Real M → Real M → Real M → Prop) (R H : Real M) :=
  ∃ S T, degree (join S T) = degree H ∧ ∀ i, F R (share S T i) H

theorem fanD (d : Three M F) : BiRegion M (fan F) := by
  intro Γ A r h u v
  apply D.exR
  apply D.exR
  let s := (RV.view (V.last A)).up
  let t := RV.view (V.last A.up)
  apply ((V.degree (s.join t)).eq (V.degree v.up.up)).and
  apply D.allN
  exact d u.up.up.up (shareD s.up t.up (Num.norm (V.last _))) v.up.up.up

theorem sectionD (d : Three M F) : BiRegion M (fun x r => OnCone (F r x)) := by
  intro Γ A x r u v
  apply D.exR
  apply allR
  let a := (RV.view (V.last A)).up
  let b := RV.view (V.last A.up)
  exact (D.TLe a b).imp (d v.up.up u.up.up b)

/-- For each prescribed lower name, suppose that almost every label
admits a cone of upper names. This produces, at the *same* upper name,
a countable family of lower names any two of which join back to it.
The bound precedes both the conull set and the choice of upper name. -/
theorem fanUpper (ad : AD M) (d : Three M F) (v : ∀ r, degreeClosed (F r))
    (a : ∀ x, AE (fun r => OnCone (F r x))) :
    ∃ k, AE (fun r => upperSet (fan F) r (join k r)) := by
  have g : degreeClosed (fan F) := by
    rintro r h h' e ⟨s,t,b,z⟩
    exact ⟨s,t,b.trans e,fun i => v r _ _ _ e (z i)⟩
  apply cofinalUpper ad (fanD d) g
  have w := ae_swap ad (sectionD d)
    (fun k => empty_price (fun x n => n (a x)) k)
  apply w.mono
  intro r q b
  have u : BiRegion M (F r) := fun x y => d (RV.const r) x y
  obtain ⟨c,t⟩ := fairBound ad u q
  let Z := join b c
  have p : ChoiceDef M (fun _ x => upperSet (F r) x (join c x)) :=
    fun _ x => upperSetD u x ((RV.const c).join x)
  obtain ⟨s,l⟩ := (shares_fair ad Z p (fun _ => t)).exists_mem
  exact ⟨join s Z,(join_l b c).trans (join_r _ _),s,Z,rfl,fun i =>
    l i _ (join_le ((join_r b c).trans (join_r _ _)) (share_le (join_l _ _) (join_r _ _) i))⟩

end Inverse
