import WeftStageData
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

open IU13B1.Large

def reflectedWorld (E : ZFCModel.{0}) :=
  (∃ δ, Woodin E δ ∧ E.mem E.omegaTwo δ) ∧ AssertionI E ∧ DyadicAgreement E ∧
    ∃ W : ZFCModel.{0}, CH W ∧ Countable W.obj ∧ ∃ P L T D φ ψ, ∃ sys : System W P L T D φ ψ,
    GroundResults sys ∧ (∃ C₀, Bank13B2.Club W C₀) ∧
      ∃ G, ∃ g : Generic (internalOrder sys.iter.orderOn) G,
        let M := Cross.graph sys.iter.orderOn
        E = extension M g ∧ FinalResults sys M g ∧ reflectedSystems sys M g

theorem woodin_reflection [Countable V.obj] (w : Woodin V δ) :
    IU16410.Consistent reflectedWorld := by
  obtain ⟨_,_,z,_,_,_,ch,_,P,L,T,D,φ,ψ,sys,a,_,_,_,_,_,_,_,_,g,_,_,_,p,b,_,u⟩ :=
    woodin_run w
  have c : Countable (Ext z).obj := extension_countable (pres V) z
  have club : Bank13B2.Club (Ext z) (Ext z).omegaTwo :=
    ⟨refl _,fun _ i => ZFCModel.larger (two_inf (Ext z)) i,fun _ j _ => j⟩
  exact ⟨_,⟨_,p,b⟩,u.2.2.2.1,u.2.2.2.2.1,Ext z,ch,c,P,L,T,D,φ,ψ,sys,a,
    ⟨_,club⟩,_,g,rfl,u,reflected_systems sys ch (Cross.graph _) g⟩

/-- A relative consistency consequence up to the two distinct traces.
The argument does not identify the last-extension witness with a real
in any of the shorter generic extensions over a reflected stage. -/
theorem reflected_consistency (w : IU16410.Consistent (fun V => ∃ δ, Woodin V δ)) :
    IU16410.Consistent reflectedWorld := by
  obtain ⟨V,b⟩ := w
  obtain ⟨δ,h⟩ := countable_woodin b
  have : Countable (Cross.hull V).obj := Cross.small_hull V
  exact woodin_reflection h

end IU13B2.Dyadic.InternalTree.Loom
