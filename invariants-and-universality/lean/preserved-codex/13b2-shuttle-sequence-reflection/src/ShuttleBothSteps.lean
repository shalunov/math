import ShuttlePresentedNames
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

open IU13B1.Large

def markedRun (V : ZFCModel.{0}) (δ : V.obj) (φ₀ : SilverLanguage.Formula (Fin 2)) :=
  ∃ G, ∃ z : Generic (first V) G,
    let W := Ext z
    Woodin W (ck z δ) ∧ CH W ∧ Countable W.obj ∧
    ∃ P L T D φ ψ, ∃ sys : System W P L T D φ ψ, GroundResults sys ∧
      ∃ X, ∃ w : DenseOn W P L X,
        let N := Cross.graph (restricted_order sys.iter.orderOn w)
        let M := Cross.graph sys.iter.orderOn
        W.AtMost N.carrier W.omegaTwo ∧ (∃ b, W.mem b (ck z δ) ∧ W.AtMost N.carrier b) ∧
        ∃ I, ∃ m : Generic (internalOrder (restricted_order sys.iter.orderOn w)) I,
          ∃ g : Generic (internalOrder sys.iter.orderOn) (Up W P L I),
            let E := extension M g
            let l := checkInclusion M g
            segment W (Up W P L I) X = I ∧ SameExtension N m M g ∧
            Woodin E (l.j (ck z δ)) ∧ E.mem E.omegaTwo (l.j (ck z δ)) ∧
            Countable E.obj ∧ FinalResults sys M g ∧ reflectedSystems sys M g ∧
            ∃ H, (∀ y, E.mem y H ↔ ∃ p ∈ I, l.j p = y) ∧
              readAll (pres V) φ₀ E (fun x => l.j (ck z x)) (l.j (filterObj (pres V) z)) H
                (l.j N.carrier) (l.j N.edges)

theorem marked_run [Countable V.obj] (w : Woodin V δ)
    (φ₀ : SilverLanguage.Formula (Fin 2)) (h₀ : silverHolds V (silverEvery φ₀)) :
    markedRun V δ φ₀ := by
  obtain ⟨_,G,z,wy,_,_,ch,_,P,L,T,D,φ,ψ,sys,s,_,_,X,d,q,h,I,m,g,j,r,_,u,f,c,y⟩ :=
    woodin_run w
  have small : Countable (Ext z).obj := extension_countable (pres V) z
  refine ⟨G,z,wy,ch,small,P,L,T,D,φ,ψ,sys,s,X,d,q,h,I,m,g,j,r,u,f,c,y,
    reflected_systems sys ch (Cross.graph _) g,?_⟩
  exact presented_tower (pres V) z (Cross.graph (restricted_order sys.iter.orderOn d))
    m (Cross.graph sys.iter.orderOn) g r φ₀ h₀

end IU13B2.Dyadic.InternalTree.Loom
