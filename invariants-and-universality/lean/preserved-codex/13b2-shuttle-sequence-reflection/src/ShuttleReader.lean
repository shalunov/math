import ShuttleSigned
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

def readerConclusion (sys : System V P L T D₀ φ ψ) (A Q₀ R₀ : V.obj) :=
  ∃ J R, V.mem J V.omegaOne ∧ V.mem V.empty J ∧ Count V J ∧ ∃ l : Cut V P J R,
    let N := Cross.graph (cut_order sys.iter.orderOn l)
    ∃ t p q τ, readsGraph N t Q₀ R₀ p q τ ∧ definedByReader N t A

theorem read_joint [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty) (m : Mounted s N₀ Y₀ U₀ S₀)
    (k : Cut V P V.omegaOne Q) (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G)
    (v : vertical V A) (a : Circuit V X Y U F) (u : V.mem i X) (d : Grid V π)
    (c : compiled V X Y K π i f) (w : constraints V D) (b : V.Map f (C V) D)
    {x : (extension M g).obj} (h : GraphTrace V Q₀ R₀ A f G (checkInclusion M g) x) :
    readerConclusion sys A Q₀ R₀ := by
  obtain ⟨J,R,j,o,r,l,g₀,e₀,_,p,τ,_,_,t⟩ := trace_cut sys k M g s.right w b x h
  obtain ⟨t₀,q,B,m₀,u₀⟩ := two_tests sys l j o s m _ t
  obtain ⟨y,y',y₀,y₁,v₀⟩ := repair_tests d v (paired_tests a u d c u₀)
  obtain ⟨z₀,e⟩ := evaluator_code d a u K
  refine ⟨J,R,j,o,r,l,t₀,p,q,τ,m₀,π,z₀,y,y',d,e.1,y₀,y₁,?_⟩
  intro i' j' i₀ j₀
  have x₀ := v₀ _ _ i₀ j₀
  exact ⟨x₀.1.trans (marked_eq e _ _ _ _ _ _ _).symm,x₀.2.trans (marked_eq e _ _ _ _ _ _ _).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
