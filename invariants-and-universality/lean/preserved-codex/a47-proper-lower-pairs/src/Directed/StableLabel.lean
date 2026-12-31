import Directed.FiniteOutput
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

namespace Labels
open RR.Internal.Consumer MaskRead
variable {D₀ : Real M → Prop} {Φ : Real M → Real M}
set_option maxHeartbeats 1900000
set_option maxRecDepth 4500

theorem no_mask_failure (ad : AD M) (B : Real M) : ¬MaskFailure B := by
  intro h
  obtain ⟨F,C,E,_,_,_,r,v,w⟩ := mask_rows h
  obtain ⟨x,⟨_,i,l,t⟩,_,_,q⟩ := (w.both (simultaneous_masks ad r v)).exists_mem
  obtain ⟨_,j,b,e,p,_,u⟩ := t B (TLe.refl _)
  obtain ⟨_,_,s⟩ := q B (TLe.refl _)
  obtain ⟨m,a,z,_,k,f⟩ := s i l
  rw [p m a z] at f
  exact u k f

theorem no_high_masks (ad : AD M) : ¬OnCone (M:=M) MaskFailure := by
  rintro ⟨B,h⟩
  exact no_mask_failure ad B (h _ (TLe.refl _))

theorem label_stability (ad : AD M) (g : DegreeMap J) (t : translated J P) :
    OnCone (StableLabel J) :=
  (stable_or_mask_failure ad g t).resolve_right (no_high_masks ad)

theorem label_stability_masks (ad : AD M) (g : DegreeMap J) (t : translated J P) :
    OnCone (fun B => AE (fun x => J (join B x) = J B ∧
      ∀ c, TLe c B → J (join B (Inverse.toggle x c)) = J B)) := by
  obtain ⟨b,h⟩ := label_stability ad g t
  refine ⟨b,fun B l => ?_⟩
  have p : Region M (fun x => J (join B x) = J B) :=
    fun x => (g.1.graph ((RV.const B).join x)).eq (V.const _)
  exact concurrent ad p (h _ l) B

theorem image_stability (ad : AD M) (g : DegreeMap J) (t : imageLaw J P) :
    OnCone (StableLabel J) :=
  label_stability ad g (t.translated g)

end Labels

end Directed
