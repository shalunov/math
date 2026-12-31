import Directed.DefectLabel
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

/-- In the exceptional case the residual family is a single, fixed
lift before any tags or digit widths are chosen. The bad label can
depend on both but is fixed before the positive set of inputs. -/
theorem slice_or_defective (ad : AD M) (g : Labels.Family J) (B : Real M) :
    SliceResult J B ∨
      ∃ (K : M.obj) (k : N M) (F : Real M → Real M) (C : Real M),
        Support J B K ∧ 0 < k ∧ (∀ x, Reads C x (F x)) ∧
        Labels.Rows B k F (fun x => Labels.Residual (J (join B x)) K k (F x)) ∧
        Diffuse k F ∧ ¬Numbered k F ∧ Defective k F := by
  rcases slice_or_unnumbered ad g B with h|⟨K,k,F,C,u,s,y,r,v,w⟩
  · exact .inl h
  exact .inr ⟨K,k,F,C,u,s,y,r,v,w,defective ad r v w⟩

def Exceptional (B : Real M) :=
  ∃ (F : Real M → Real M) (C E : Real M), Field (fun x => (F x).v) ∧
    (∀ x, Reads C x (F x)) ∧ Small E ∧
    let D := fun x => ¬AllOpen E x
    let T := fun x => repeatRow (F x)
    Labels.Rows B (S 0) T D ∧ Diffuse (S 0) T ∧ ¬Numbered (S 0) T ∧
      AE (Fails B (S 0) T D) ∧ Defective (S 0) T

theorem exceptional (ad : AD M) (s : MaskFailure B) : Exceptional B := by
  obtain ⟨F,C,E,g,h,q,r,v,w,y⟩ := unnumbered ad s
  exact ⟨F,C,E,g,h,q,r,v,w,y,defective ad r v w⟩

theorem stable_or_exceptional (ad : AD M) (g : DegreeMap J) (t : translated J P) :
    OnCone (StableLabel J) ∨ OnCone (M:=M) Exceptional := by
  rcases stable_or_mask_failure ad g t with a|⟨b,h⟩
  · exact .inl a
  exact .inr ⟨b,fun B u => exceptional ad (h _ u)⟩

end Predictor

end Directed
