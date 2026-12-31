import Directed.MaskVariation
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
variable {τ : N M → Real M → N M} {p₀ : N M → Real M → N M → N M}

theorem positive_inter {U : Real M → Prop} (v : Positive D) (a : AE U) :
    Positive (meet D U) := by
  obtain ⟨n,t⟩ := v
  refine ⟨S n,fun h => t ((h.either (a (S n))).sub ?_)⟩
  exact fun x y => or_iff_not_imp_right.mpr (fun u => ⟨y,not_not.mp u⟩)

def MaskDefect (B : Real M) (F : Real M → Real M) (k : N M) (D : Real M → Prop) :=
  ∀ τ, TagD τ → ∀ b : N M, S 1 ≤ b →
    ∃ (f : Fn M) (h : Inside f), Fits f k (signal F τ) ∧
      ∃ i, i < k ∧ Positive (fun x => Defect f i x b ∧ Fails B k F D x ∧ AllMasks B F k τ h x)

theorem mask_defect (ad : AD M) (r : Labels.Rows B k F D) (v : Diffuse k F)
    (w : AE (Fails B k F D)) : MaskDefect B F k D := by
  intro τ u b l
  have a : MapD F := fun x => r.field.graph x
  have t := book_in (signalD a u) k
  have s := fits_book ad (signalD a u) k
  have p : ¬Numbered k F := fun z => no_failed_mask ad r z w
  obtain ⟨i,y,j⟩ := fixed_defect ad a v p u t s l
  exact ⟨_,t,s,i,y,positive_inter j (w.both (concurrent_change ad r u t s))⟩

def ExceptionalMasks (B : Real M) :=
  ∃ (F : Real M → Real M) (C E : Real M), Field (fun x => (F x).v) ∧
    (∀ x, Reads C x (F x)) ∧ Small E ∧
    let D := fun x => ¬AllOpen E x
    let T := fun x => repeatRow (F x)
    Labels.Rows B (S 0) T D ∧ Diffuse (S 0) T ∧ AE (Fails B (S 0) T D) ∧
      MaskDefect B T (S 0) D

theorem stable_or_defective_masks (ad : AD M) (g : DegreeMap J) (t : translated J P) :
    OnCone (StableLabel J) ∨ OnCone (M:=M) ExceptionalMasks := by
  rcases stable_or_mask_failure ad g t with a|⟨b,h⟩
  · exact .inl a
  refine .inr ⟨b,fun B u => ?_⟩
  obtain ⟨F,C,E,l,s,z,r,v,w⟩ := mask_rows (h _ u)
  exact ⟨F,C,E,l,s,z,r,v,w,mask_defect ad r v w⟩

end Predictor

end Directed
