import Directed.MaskRecovery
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


namespace MaskRead
open RR.Internal.Consumer RR.Internal.Listing.Path
variable {D : Real M → Prop} {F : Real M → Real M}
variable {L : Engine M} {r : Op M}
set_option maxHeartbeats 1800000

open Labels

/-- A finite-output failure would have to occur for actual,
simultaneously selected diffuse representatives which are not a
countable union of injective pieces on any conull domain. -/
theorem slice_or_unnumbered (ad : AD M) (g : Family J) (B : Real M) :
    SliceResult J B ∨
      ∃ (K : M.obj) (k : N M) (F : Real M → Real M) (C : Real M),
        Support J B K ∧ 0 < k ∧ (∀ x, Reads C x (F x)) ∧
        Rows B k F (fun x => Residual (J (join B x)) K k (F x)) ∧
        Diffuse k F ∧ ¬Numbered k F := by
  obtain ⟨K,k,F,C,p,_,v,r,d⟩ := finite_lift ad g B
  apply or_iff_not_imp_left.mpr
  intro u
  have t := mt (from_rows p r) u
  exact ⟨K,k,F,C,p,positive_width r t,v,r,d,mt (recover_input ad r) t⟩

def Unnumbered (B : Real M) :=
  ∃ (F : Real M → Real M) (C E : Real M), Field (fun x => (F x).v) ∧
    (∀ x, Reads C x (F x)) ∧ Small E ∧
    let D := fun x => ¬AllOpen E x
    let T := fun x => repeatRow (F x)
    Rows B (S 0) T D ∧ Diffuse (S 0) T ∧ ¬Numbered (S 0) T ∧
      AE (Fails B (S 0) T D)

theorem unnumbered (ad : AD M) (x : MaskFailure B) : Unnumbered B := by
  obtain ⟨F,C,E,a,h,v,r,q,f⟩ := mask_rows x
  exact ⟨F,C,E,a,h,v,r,q,fun w => no_failed_mask ad r w f,f⟩

theorem stable_or_unnumbered (ad : AD M) (g : DegreeMap J) (t : translated J P) :
    OnCone (StableLabel J) ∨ OnCone (M:=M) Unnumbered := by
  rcases stable_or_mask_failure ad g t with a|⟨b,h⟩
  · exact Or.inl a
  exact Or.inr ⟨b,fun B u => unnumbered ad (h _ u)⟩

end MaskRead

end Directed
