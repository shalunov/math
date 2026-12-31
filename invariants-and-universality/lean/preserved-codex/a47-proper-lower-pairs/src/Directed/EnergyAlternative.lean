import Directed.EnergyGrowth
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
variable {T : N M → Real M → Real M}
variable {τ : N M → Real M → N M} {p₀ : N M → Real M → N M → N M}

theorem diffuse_energy (ad : AD M) (g : FamilyD M T) (h : Inside f) (a : Fits f k T)
    (v : ∀ i, i < k → ∀ Y, AE (fun x => T i x ≠ Y)) :
    AE (fun x => ∀ i, i < k → ¬∃ e, finiteEnergy f i e x) := by
  let L := fun i x => i < k → ¬∃ e, finiteEnergy f i e x
  have p : ChoiceDef M L := by
    intro Γ A _ _ i x
    apply IU823FO.D.imp (i.lt (Num.const k))
    apply IU823FO.D.neg
    apply IU823FO.D.exN
    exact finiteEnergyD h i.up (Num.norm (V.last A)) x.up
  have q (i) : AE (L i) := by
    by_cases e : i < k
    · have w : ChoiceDef M (fun b x => ¬finiteEnergy f i b x) :=
        fun b x => (finiteEnergyD h (Num.const i) b x).neg
      apply (all_fair ad w (finiteEnergy_null ad g h a e (v i e))).mono
      rintro x t _ ⟨l,u⟩
      exact t l u
    exact (random_ae (sample i)).mono fun _ _ z => (e z).elim
  exact all_fair ad p q

def Defect (f : Fn M) (i : N M) (x : Real M) (b : N M) :=
  ¬Three f i x b ∨ (Free f i x b ∧ ¬∃ e, finiteEnergy f i e x)

theorem energy_defect (ad : AD M) (g : MapD F) (v : Diffuse k F)
    (w : ¬ Numbered k F) (a : TagD τ) (h : Inside f)
    (z : Fits f k (signal F τ)) (b : S 1 ≤ b₀) :
    Positive (fun x => ∃ i, i < k ∧ Defect f i x b₀) := by
  apply Classical.byContradiction
  intro q
  have c : AE (fun x => ¬∃ i, i < k ∧ Defect f i x b₀) := by
    intro n
    have y : Thin (fun x => ∃ i, i < k ∧ Defect f i x b₀) n :=
      not_not.mp fun l => q ⟨n,l⟩
    exact y.sub fun _ y => not_not.mp y
  have s := diffuse_energy ad (signalD g a) h z (fun _ t => signal_diffuse v τ t)
  apply w
  apply revealed_numbered g a (predictD h (S b₀)) (ltS.mpr (zle _))
  apply ((c.both s).both (prediction_alternative ad g v a h z b)).mono
  rintro x ⟨⟨u,t⟩,r⟩ i l
  have e : Three f i x b₀ := not_not.mp fun z => u ⟨i,l,.inl z⟩
  exact (r i l e).resolve_right fun y => u ⟨i,l,.inr ⟨y.1,t i l⟩⟩

end Predictor

end Directed
