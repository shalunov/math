import WeftCodedPossibility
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

def definedByReader (M : Presentation O) (r : GraphReader V) (A : V.obj) :=
  ∃ π z a b, Grid V π ∧ V.mem z (C V) ∧ V.mem a (C V) ∧ V.mem b (C V) ∧
    ∀ x y, V.mem x (C V) → V.mem y (C V) →
      (V.atPair A x y ↔ markedPossible M r π z a b x y True) ∧
      (¬V.atPair A x y ↔ markedPossible M r π z a b x y False)

theorem real_tests [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (k : Cut V P V.omegaOne Q) (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G) (A : V.obj) (v₀ : vertical V A) :
    let E := extension M g
    let e := checkInclusion M g
    ∃ Q₀ R₀, ∃ s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty, (∃ N Y U S, Mounted s N Y U S) ∧
    ∃ r v H, OnOld V Q₀ R₀ G e r v H ∧
      (∀ x, V.mem x (C V) → ∃ y, V.mem y (C V) ∧ e.j y = E.app v (e.j x)) ∧
    ∀ Z, BorelC E Z →
      (∀ x, V.mem x (C V) → (E.mem (e.j x) Z ↔ E.atPair (e.j A) (e.j x) (E.app v (e.j x)))) →
    ∃ J R, V.mem J V.omegaOne ∧ V.mem V.empty J ∧ Count V J ∧ ∃ l : Cut V P J R,
      let N := Cross.graph (cut_order sys.iter.orderOn l)
      ∃ t p q τ, readsGraph N t Q₀ R₀ p q τ ∧ definedByReader N t A := by
  intro E e
  obtain ⟨Q₀,R₀,s,m,r,v,H,o,l,u⟩ := all_tests sys k M g A v₀
  refine ⟨Q₀,R₀,s,m,r,v,H,o,l,?_⟩
  intro Z z w
  obtain ⟨X,Y,K,U,F,i,π,_,c,b,d,_,J,R,n,h,j,p,_,_,_,p₀,τ,_,_,t₀,q,_,x,_,a,a',y,y',t⟩ :=
    u Z z w
  obtain ⟨z₀,v⟩ := evaluator_code d c b K
  refine ⟨J,R,n,h,j,p,t₀,p₀,q,τ,x,π,z₀,a,a',d,v.1,y,y',?_⟩
  intro i' j' p' b'
  have l₀ := t _ _ p' b'
  exact ⟨l₀.1.trans (marked_eq v _ _ _ _ _ _ _).symm,l₀.2.trans (marked_eq v _ _ _ _ _ _ _).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
