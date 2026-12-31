import Directed.EnergyAlternative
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
variable {τ : N M → Real M → N M} {p₀ : N M → Real M → N M → N M}

theorem fixed_defect (ad : AD M) (g : MapD F) (v : Diffuse k F)
    (w : ¬ Numbered k F) (a : TagD τ) (h : Inside f)
    (z : Fits f k (signal F τ)) (b : S 1 ≤ b₀) :
    ∃ i, i < k ∧ Positive (fun x => Defect f i x b₀) := by
  apply Classical.byContradiction
  intro n
  let P := fun i x => i < k → Revealed F τ (predict f (S b₀)) (S b₀) i x
  have p : ChoiceDef M P := fun i x => (i.lt (Num.const k)).imp
    (revealedD g a (predictD h (S b₀)) _ i x)
  apply w
  apply revealed_numbered g a (predictD h (S b₀)) (ltS.mpr (zle _))
  apply all_fair ad p
  intro i
  by_cases l : i < k
  · have s : AE (fun x => ¬Defect f i x b₀) := by
      intro j
      have q : Thin (fun x => Defect f i x b₀) j :=
        not_not.mp fun y => n ⟨i,l,j,y⟩
      exact q.sub fun _ t => not_not.mp t
    have q := diffuse_energy ad (signalD g a) h z (fun _ t => signal_diffuse v τ t)
    apply ((s.both q).both (prediction_alternative ad g v a h z b)).mono
    rintro x ⟨⟨u,t⟩,r⟩ _
    have e : Three f i x b₀ := not_not.mp fun z => u (.inl z)
    exact (r i l e).resolve_right fun y => u (.inr ⟨y.1,t i l⟩)
  exact (random_ae (sample i)).mono fun _ _ u => (l u).elim

def Defective (k : N M) (F : Real M → Real M) :=
  ∀ τ, TagD τ → ∀ b : N M, S 1 ≤ b →
    let f := book (signal F τ) k
    Inside f ∧ Fits f k (signal F τ) ∧ ∃ i, i < k ∧ Positive (fun x => Defect f i x b)

theorem defective (ad : AD M) (r : Labels.Rows B k F D) (v : Diffuse k F)
    (w : ¬ Numbered k F) : Defective k F := by
  intro τ a b h
  have g : MapD F := fun x => r.field.graph x
  have u := book_in (signalD g a) k
  have p := fits_book ad (signalD g a) k
  exact ⟨u,p,fixed_defect ad g v w a u p h⟩

end Predictor

end Directed
